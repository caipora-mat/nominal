import Nominal.Syntax.Concrete

/-!
# Tests for printing and for the quotation syntax
-/

-- Test files consist of `#` commands.
set_option linter.hashCommand false

namespace NominalTest

open Nominal Nominal.Concrete

/-! ### Terms round-trip through `nom{ … }` and `toString` -/

#guard toString nom{a} == "a"
#guard toString nom{X} == "X"
#guard toString nom{f()} == "f()"
#guard toString nom{⟨a⟩f(X, (a b)(b c)·Y, g())} == "⟨a⟩f(X, (a b)(b c)·Y, g())"
#guard toString nom{⟨a⟩⟨b⟩(f(a, b))} == "⟨a⟩⟨b⟩f(a, b)"

/-! ### Suspensions are written in composition order -/

-- `(a b)(b c)·Y` applies `(b c)` first, so the list starts with `(b, c)`.
#guard nom{(a b)(b c)·Y} matches .mvar [("b", "c"), ("a", "b")] "Y"
#guard LPerm.toString [("b", "c"), ("a", "b")] == "(a b)(b c)"
#guard LPerm.toString ([] : LPerm String) == ""

/-! ### Escapes, constraints and problems -/

#guard toString nom{f({nom{⟨a⟩X}}, b)} == "f(⟨a⟩X, b)"
#guard toString (nom[a #? X, X ≈? f(Y)] : UProblem) == "[a #? X, X ≈? f(Y)]"

/-! ### Contexts print sorted, substitutions in list order -/

#guard Context.toString ({("b", "Y"), ("a", "Z"), ("a", "Y")} : Context String String) ==
  "{a # Y, a # Z, b # Y}"
#guard Context.toString (∅ : Context String String) == "{}"
#guard Subst.toString ([("X", nom{a}), ("Y", nom{(a b)·Z})] : Subst String String String) ==
  "[X ↦ a, Y ↦ (a b)·Z]"

/-! ### Printing is generic in the atom and metavariable types -/

#guard toString (ntm.abs 1 (.mvar [(1, 2), (2, 3)] 0) : ntm String ℕ ℕ) == "⟨1⟩(2 3)(1 2)·0"

/-! ### Case errors in the quotation syntax -/

/-- error: expected an atom (lowercase identifier), got 'X' -/
#guard_msgs in
#check nom{⟨X⟩a}

/-- error: expected a metavariable (uppercase identifier), got 'c' -/
#guard_msgs in
#check nom{(a b)·c}

/-- error: expected an atom (lowercase identifier), got 'X' -/
#guard_msgs in
#check nom[X #? a]

end NominalTest
