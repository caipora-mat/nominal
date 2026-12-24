import Nominal.Syntax.Unification.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# Printing nominal syntax

Paper-style printing for permutations, nominal terms, constraints, freshness contexts,
substitutions and unification results, so that they can be inspected with `#eval`.

## Conventions

* A permutation `π : LPerm 𝔸` is printed in **composition order**. `LPerm.apply` applies the
  head of the list first, so `[(a, b), (b, c)]` is the permutation `(b c) ∘ (a b)` and is
  printed `(b c)(a b)`. The identity prints as the empty string.
* Terms print as `a`, `X`, `(a b)·X`, `f(t₁, …, tₙ)` and `⟨a⟩t`; constants print as `f()`.
* Constraints print as `s ≈? t` and `a #? t`.
* A context prints as `{a # X, b # Y}`, sorted lexicographically, so the output is
  deterministic. This needs `LinearOrder` on atoms and metavariables (both hold for
  `String` and `ℕ`) and avoids Mathlib's `unsafe` `Repr (Finset _)`.
* A substitution prints as `[X ↦ t, Y ↦ u]`, in list order.

## Main definitions

* `LPerm.toString`, `ntm.toString`, `UnifConstraint.toString`
* `Context.toSortedList`, `Context.toString`
* `Subst.toString`
* `formatSolution` — prints the result of `UnifProblem.solve`.

No instance is declared on `Subst` or `Context`: both are abbreviations (of a list of pairs
and of a `Finset`), and an instance on them would override printing of unrelated lists and
finite sets.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

section Terms

variable [ToString F] [ToString X] [ToString 𝔸]

/-- Prints a permutation in composition order: the last transposition applied comes first. -/
def LPerm.toString (π : LPerm 𝔸) : String :=
  String.join (π.reverse.map fun (a, b) => s!"({a} {b})")

/-- Paper-style printing of a nominal term. -/
def ntm.toString : ntm F X 𝔸 → String
  | .atm a      => ToString.toString a
  | .mvar π x   => if π.isEmpty then ToString.toString x else s!"{LPerm.toString π}·{x}"
  | .fapp f ts  => s!"{f}({ntm.toString.list ts})"
  | .abs a t    => s!"⟨{a}⟩{ntm.toString t}"
where
  /-- Comma-separated printing of a list of arguments. -/
  list : List (ntm F X 𝔸) → String
    | []      => ""
    | [t]     => ntm.toString t
    | t :: ts => ntm.toString t ++ ", " ++ list ts

instance : ToString (ntm F X 𝔸) := ⟨ntm.toString⟩

instance : Repr (ntm F X 𝔸) := ⟨fun t _ => .text t.toString⟩

/-- Prints `s ≈? t` or `a #? t`. -/
def UnifConstraint.toString : UnifConstraint F X 𝔸 → String
  | .unif s t  => s!"{s} ≈? {t}"
  | .fresh a t => s!"{a} #? {t}"

instance : ToString (UnifConstraint F X 𝔸) := ⟨UnifConstraint.toString⟩

instance : Repr (UnifConstraint F X 𝔸) := ⟨fun c _ => .text c.toString⟩

/-- Prints a substitution as `[X ↦ t, Y ↦ u]`, in list order. -/
def Subst.toString (σ : Subst F X 𝔸) : String :=
  "[" ++ ", ".intercalate (σ.map fun (x, t) => s!"{x} ↦ {t}") ++ "]"

end Terms

section Contexts

variable [LinearOrder 𝔸] [LinearOrder X]

/-- The elements of a freshness context, sorted lexicographically. Computable. -/
def Context.toSortedList (Γ : Context 𝔸 X) : List (𝔸 × X) :=
  ((Γ.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

variable [ToString X] [ToString 𝔸]

/-- Prints a freshness context as `{a # X, b # Y}`, sorted. -/
def Context.toString (Γ : Context 𝔸 X) : String :=
  "{" ++ ", ".intercalate (Γ.toSortedList.map fun (a, x) => s!"{a} # {x}") ++ "}"

variable [ToString F]

/-- Prints the result of `UnifProblem.solve`: `Γ = {…}, σ = […]`, or `fail`. -/
def formatSolution : Option (Context 𝔸 X × Subst F X 𝔸) → String
  | none        => "fail"
  | some (Γ, σ) => s!"Γ = {Γ.toString}, σ = {Subst.toString σ}"

end Contexts

end Nominal
