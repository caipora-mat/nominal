import Nominal.Syntax.Concrete

/-!
# Regression tests for `UnifProblem.solve`

Each problem is checked in two ways:

* `#guard_msgs` fixes the printed result of `#unify`;
* `solvesItself` checks that a returned `(Γ, σ)` satisfies the problem, i.e. that
  `Γ` entails every constraint of `Pσ`, read with `≈?` as `≈α`.
-/

-- Test files consist of `#` commands.
set_option linter.hashCommand false

namespace NominalTest

open Nominal Nominal.Concrete

/-- `solve P` returns a pair `(Γ, σ)` and `Γ ⊢ Pσ`. -/
def solvesItself (P : UProblem) : Bool :=
  match P.solve with
  | none        => false
  | some (Γ, σ) => (P.applySubst σ).toConstraint.all (·.Entails Γ)

/-! ### Solvable problems -/

/-- info: Γ = {a # Y}, σ = [X ↦ (b a)·Y] -/
#guard_msgs in
#unify nom[⟨a⟩X ≈? ⟨b⟩Y]
#guard solvesItself nom[⟨a⟩X ≈? ⟨b⟩Y]

/-- info: Γ = {c # Y}, σ = [Z ↦ (b c)·Y] -/
#guard_msgs in
#unify nom[⟨c⟩Z ≈? ⟨b⟩Y]
#guard solvesItself nom[⟨c⟩Z ≈? ⟨b⟩Y]

/-- info: Γ = {a # Y}, σ = [X ↦ f(Y, b)] -/
#guard_msgs in
#unify nom[a #? X, X ≈? f(Y, b)]
#guard solvesItself nom[a #? X, X ≈? f(Y, b)]

/-- info: Γ = {a # Y}, σ = [X ↦ f(a, (b a)·Y)] -/
#guard_msgs in
#unify nom[⟨a⟩X ≈? ⟨b⟩f(b, Y), a #? Y]
#guard solvesItself nom[⟨a⟩X ≈? ⟨b⟩f(b, Y), a #? Y]

/-- info: Γ = {}, σ = [X ↦ Y] -/
#guard_msgs in
#unify nom[X ≈? Y]

/-- info: Γ = {}, σ = [X ↦ a, Y ↦ a] -/
#guard_msgs in
#unify nom[f(X, Y) ≈? f(Y, a)]
#guard solvesItself nom[f(X, Y) ≈? f(Y, a)]

/-- info: Γ = {a # X, b # X}, σ = [] -/
#guard_msgs in
#unify nom[(a b)·X ≈? X]
#guard solvesItself nom[(a b)·X ≈? X]

/-- info: Γ = {}, σ = [] -/
#guard_msgs in
#unify nom[a #? ⟨a⟩X]

/-- info: Γ = {}, σ = [] -/
#guard_msgs in
#unify nom[⟨a⟩⟨b⟩f(a, b) ≈? ⟨b⟩⟨a⟩f(b, a)]

/-- info: Γ = {}, σ = [] -/
#guard_msgs in
#unify nom[a ≈? a]

/-- info: Γ = {}, σ = [] -/
#guard_msgs in
#unify nom[]

/-! ### Unsolvable problems -/

/-- info: fail -/
#guard_msgs in
#unify nom[a #? X, X ≈? f(Y, a)]

-- occurs check
/-- info: fail -/
#guard_msgs in
#unify nom[X ≈? f(X)]
#guard (UnifProblem.solve nom[X ≈? f(X)]).isNone

-- symbol clash and arity mismatch
/-- info: fail -/
#guard_msgs in
#unify nom[f(a) ≈? g(a)]

/-- info: fail -/
#guard_msgs in
#unify nom[f(a) ≈? f(a, b)]

/-- info: fail -/
#guard_msgs in
#unify nom[a #? a]

/-- info: fail -/
#guard_msgs in
#unify nom[a ≈? b]

/-- info: fail -/
#guard_msgs in
#unify nom[⟨a⟩⟨b⟩f(a, b) ≈? ⟨b⟩⟨a⟩f(a, b)]

end NominalTest
