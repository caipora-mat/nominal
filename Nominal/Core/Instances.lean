import Nominal.Core.Name
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.String.Basic

/-!
# Concrete name types

Instances of `Name` for the usual concrete types, so that the library can be used
(and evaluated) without users having to declare their own atom type.

## Instances

* `Name ℕ` — natural numbers as atoms.
* `Name String` — strings as atoms; used by the test suite `NominalTest`.
-/

namespace Nominal.Core

instance : Name ℕ := { dec := inferInstance }

instance : Name String := { dec := inferInstance }

end Nominal.Core
