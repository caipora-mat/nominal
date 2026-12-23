import Nominal
import NominalTest.Concrete

/-!
# Tests for the judgment API

Each `example` uses one part of `Nominal.Syntax.Judgments` the way a proof author would, so
the file stops compiling if that part breaks.
-/

namespace NominalTest

open Nominal Nominal.Core

section Generic

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-! ### Rule lemmas: `simp` alone, without unfolding `fresh` or `alphaEquiv` -/

example (Γ : Context 𝔸 X) (a b : 𝔸) (hab : a ≠ b) (f : F) (t : ntm F X 𝔸) :
    (Γ ⊢ a # .abs b (.fapp f [.atm b, t])) = true ↔ (Γ ⊢ a # t) = true := by
  simp [hab]

example (Γ : Context 𝔸 X) (a : 𝔸) (t : ntm F X 𝔸) : (Γ ⊢ a # .abs a t) = true := by
  simp

example (Γ : Context 𝔸 X) (f : F) (a : 𝔸) (s t : ntm F X 𝔸) :
    (Γ ⊢ .fapp f [s, .atm a] ≈α .fapp f [t, .atm a]) = true ↔ (Γ ⊢ s ≈α t) = true := by
  simp

example (Γ : Context 𝔸 X) (a : 𝔸) (π : LPerm 𝔸) (x : X) :
    (Γ ⊢ (.atm a : ntm F X 𝔸) ≈α .mvar π x) = false := by
  simp

-- The `abs` rule with distinct binders leaves a swap, which `simp` also evaluates.
example (Γ : Context 𝔸 X) (a b : 𝔸) (hab : a ≠ b) :
    (Γ ⊢ (.abs a (.atm a) : ntm F X 𝔸) ≈α .abs b (.atm b)) = true := by
  simp [hab, hab.symm]

/-! ### `alphaSetoid`: α-equivalent terms are equal in the quotient -/

example (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) :
    Quotient.mk (alphaSetoid Γ) s = Quotient.mk (alphaSetoid Γ) t ↔ (Γ ⊢ s ≈α t) = true :=
  Quotient.eq.trans (alphaSetoid_r Γ s t)

/-! ### Rule induction: both judgments are preserved when the context grows -/

example (Γ Δ : Context 𝔸 X) (hΓΔ : Γ ⊆ Δ) (a : 𝔸) (t : ntm F X 𝔸)
    (h : (Γ ⊢ a # t) = true) : (Δ ⊢ a # t) = true := by
  induction t, h using fresh_induction with
  | atom hb => simpa using hb
  | var hm => simpa using hΓΔ hm
  | abs1 => simp
  | abs2 _ _ ih => simp [ih]
  | app _ ih => simpa using ih

example (Γ Δ : Context 𝔸 X) (hΓΔ : Γ ⊆ Δ) (s t : ntm F X 𝔸)
    (h : (Γ ⊢ s ≈α t) = true) : (Δ ⊢ s ≈α t) = true := by
  induction s, t, h using alphaEquiv_induction with
  | atom a => simp
  | var hx => simpa using fun n hn => hΓΔ (hx n hn)
  | abs1 _ ih => simpa using ih
  | abs2 hab _ hb ih => simpa [hab] using ⟨ih, fresh_mono hΓΔ _ _ hb⟩
  | app _ ih => simpa using ih.imp fun _ _ ⟨_, h⟩ => h

end Generic

/-! ### Concrete terms -/

example : Quotient.mk (alphaSetoid ∅) nom{⟨a⟩f(a)} = Quotient.mk (alphaSetoid ∅) nom{⟨b⟩f(b)} :=
  Quotient.sound (show (∅ ⊢ nom{⟨a⟩f(a)} ≈α nom{⟨b⟩f(b)}) = true by simp)

end NominalTest
