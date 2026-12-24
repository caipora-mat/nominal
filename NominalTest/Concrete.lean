import Nominal.Syntax.Unification.Algorithm
import Nominal.Syntax.Pretty
import Nominal.Core.Instances
import Mathlib.Data.String.Basic

/-!
# Concrete syntax for nominal terms and unification problems

A concrete instance of the syntax, with `String` as the type of function symbols,
metavariables and atoms, and a quotation syntax that follows the paper notation.

This is a helper for writing readable tests. It lives in the test library, not in `Nominal`,
so that its tokens (`nom{`, `nom[`, `≈?`, `#?`, `#unify`) do not reach users of the library.

## Quotation syntax

Inside `nom{ … }` (a term) and `nom[ … ]` (a unification problem):

* `a` — an identifier starting with a lowercase letter is the atom `"a"`;
* `X` — an identifier starting with an (ASCII) uppercase letter is the metavariable `"X"`
  under the identity permutation;
* `(a b)(c d)·X` — a suspension, with the permutation written in composition order:
  `(c d)` is applied first. It elaborates to the list `[("c", "d"), ("a", "b")]`, since
  `LPerm.apply` applies the head of the list first, and prints back as written;
* `f(t₁, …, tₙ)` — application of the function symbol `"f"` (no space before the
  parenthesis); `f()` is a constant;
* `⟨a⟩t` — abstraction of the atom `a` in `t`;
* `(t)` — grouping;
* `{e}` — escape to a Lean term `e : Term`.

Constraints are written `s ≈? t` and `a #? t`, separated by commas inside `nom[ … ]`.

The command `#unify P` runs `UnifProblem.solve` on `P` and prints the result, e.g.

```
#unify nom[⟨a⟩X ≈? ⟨b⟩Y]   -- Γ = {a # Y}, σ = [X ↦ (b a)·Y]
```

## Main definitions

* `NominalTest.Term`, `NominalTest.Constr`, `NominalTest.UProblem`
* `nom{ … }`, `nom[ … ]`, `#unify`
-/

namespace NominalTest

open Nominal Nominal.Core

/-- Nominal terms with `String` function symbols, metavariables and atoms. -/
abbrev Term := ntm String String String

/-- Unification constraints over `Term`. -/
abbrev Constr := UnifConstraint String String String

/-- Unification problems over `Term`. -/
abbrev UProblem := UnifProblem String String String

/-- Nominal terms in the quotation syntax `nom{ … }`. -/
declare_syntax_cat nterm

/-- A transposition `(a b)` in a suspension. -/
declare_syntax_cat nswap

/-- A constraint `s ≈? t` or `a #? t` in the quotation syntax `nom[ … ]`. -/
declare_syntax_cat nconstr

syntax "(" ident ident ")" : nswap

syntax ident : nterm
syntax ident noWs "(" nterm,* ")" : nterm
syntax "⟨" ident "⟩" nterm : nterm
syntax nswap+ "·" ident : nterm
syntax "(" nterm ")" : nterm
syntax "{" term "}" : nterm

syntax nterm " ≈? " nterm : nconstr
syntax ident " #? " nterm : nconstr

/-- `nom{ t }` is the `Term` written `t` in paper notation. -/
syntax "nom{" nterm "}" : term

/-- `nom[ c₁, …, cₙ ]` is the `UProblem` with constraints `c₁, …, cₙ`. -/
syntax "nom[" nconstr,* "]" : term

/-- The name of an identifier as a plain string. -/
def identStr (id : Lean.Ident) : String :=
  id.getId.eraseMacroScopes.toString (escape := false)

/-- Whether an identifier names a metavariable, i.e. starts with an uppercase letter. -/
def isMVarIdent (id : Lean.Ident) : Bool :=
  ((identStr id).toList.head?.map Char.isUpper).getD false

/-- The string literal naming an atom; fails on uppercase identifiers. -/
def atomLit (id : Lean.Ident) : Lean.MacroM (Lean.TSyntax `term) := do
  if isMVarIdent id then
    Lean.Macro.throwErrorAt id s!"expected an atom (lowercase identifier), got '{identStr id}'"
  return Lean.quote (identStr id)

/-- The string literal naming a metavariable; fails on lowercase identifiers. -/
def mvarLit (id : Lean.Ident) : Lean.MacroM (Lean.TSyntax `term) := do
  unless isMVarIdent id do
    Lean.Macro.throwErrorAt id
      s!"expected a metavariable (uppercase identifier), got '{identStr id}'"
  return Lean.quote (identStr id)

/-- Translates the quotation syntax of a term into a Lean term of type `Term`. -/
partial def expandNTerm : Lean.TSyntax `nterm → Lean.MacroM (Lean.TSyntax `term)
  | `(nterm| $x:ident) => do
      if isMVarIdent x then
        `((ntm.mvar [] $(Lean.quote (identStr x)) : NominalTest.Term))
      else
        `((ntm.atm $(Lean.quote (identStr x)) : NominalTest.Term))
  | `(nterm| $f:ident($ts,*)) => do
      let ts ← ts.getElems.mapM expandNTerm
      `((ntm.fapp $(Lean.quote (identStr f)) [$ts,*] : NominalTest.Term))
  | `(nterm| ⟨$a:ident⟩ $t) => do
      `((ntm.abs $(← atomLit a) $(← expandNTerm t) : NominalTest.Term))
  | `(nterm| $sws:nswap* · $x:ident) => do
      let pairs ← sws.reverse.mapM fun
        | `(nswap| ($a:ident $b:ident)) => do `(($(← atomLit a), $(← atomLit b)))
        | _ => Lean.Macro.throwUnsupported
      `((ntm.mvar [$pairs,*] $(← mvarLit x) : NominalTest.Term))
  | `(nterm| ($t)) => expandNTerm t
  | `(nterm| {$e}) => `(($e : NominalTest.Term))
  | _ => Lean.Macro.throwUnsupported

/-- Translates the quotation syntax of a constraint into a Lean term of type `Constr`. -/
def expandNConstr : Lean.TSyntax `nconstr → Lean.MacroM (Lean.TSyntax `term)
  | `(nconstr| $s:nterm ≈? $t:nterm) => do
      `((UnifConstraint.unif $(← expandNTerm s) $(← expandNTerm t) : NominalTest.Constr))
  | `(nconstr| $a:ident #? $t:nterm) => do
      `((UnifConstraint.fresh $(← atomLit a) $(← expandNTerm t) : NominalTest.Constr))
  | _ => Lean.Macro.throwUnsupported

macro_rules
  | `(nom{ $t }) => expandNTerm t

macro_rules
  | `(nom[ $cs,* ]) => do
      let cs ← cs.getElems.mapM expandNConstr
      `(([$cs,*] : NominalTest.UProblem))

/-- `#unify P` solves the unification problem `P : UProblem` and prints the result. -/
macro "#unify " P:term : command =>
  `(#eval IO.println (Nominal.formatSolution
      (Nominal.UnifProblem.solve ($P : NominalTest.UProblem))))

end NominalTest
