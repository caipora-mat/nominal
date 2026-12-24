import Nominal.Syntax.Terms
import Nominal.Syntax.LPerm
import Nominal.Syntax.Freshness

/-!
# α-equivalence

The α-equivalence judgment `Γ ⊢ s ≈α t`, computed by the `Bool`-valued `alphaEquiv` (with
`alphaEquivList` for argument lists). Its properties are proved in the other files of
`Nominal.Syntax.AlphaEquiv`.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

mutual
  def alphaEquiv
    (Γ : Context 𝔸 X) : ntm F X 𝔸 → ntm F X 𝔸 → Bool
    | ntm.atm a, ntm.atm b => a = b
    | ntm.mvar π x, ntm.mvar π' y => x = y ∧ (∀ n ∈ ds π π', (n, x) ∈ Γ)
    | ntm.fapp f ss, ntm.fapp g ts => f = g ∧ alphaEquivList Γ ss ts
    | ntm.abs a s, ntm.abs b t =>
        if a = b then alphaEquiv Γ s t
        else alphaEquiv Γ (ntm.permute [(b, a)] s) t ∧ fresh Γ b s
    | _, _ => false

  def alphaEquivList
    (Γ : Context 𝔸 X) : List (ntm F X 𝔸) → List (ntm F X 𝔸) → Bool
    | [], [] => true
    | s :: ss, t :: ts => alphaEquiv Γ s t ∧ alphaEquivList Γ ss ts
    | _,  _  => false
end

/-- Alpha-equivalence judgment: `Γ ⊢ s ≈α t` means `s` and `t` are alpha-equivalent under context `Γ`. -/
scoped notation:50 Γ:51 " ⊢ " s:51 " ≈α " t:51 => alphaEquiv Γ s t

end Nominal
