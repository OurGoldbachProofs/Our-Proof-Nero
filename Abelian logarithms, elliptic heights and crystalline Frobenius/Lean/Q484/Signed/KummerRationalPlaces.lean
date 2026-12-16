import Q484.Signed.KummerActualPlaces

namespace Q484.Signed
open WeierstrassCurve.Affine
noncomputable section

local instance kummerPrimeFact (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

abbrev RationalPlace := Option Nat.Primes

def rationalCompletion : RationalPlace → Type
  | none => ℝ
  | some q => ℚ_[q.val]

instance rationalCompletionField : ∀ v : RationalPlace, Field (rationalCompletion v)
  | none => inferInstanceAs (Field ℝ)
  | some q => inferInstanceAs (Field ℚ_[q.val])

instance rationalCompletionCharZero : ∀ v : RationalPlace, CharZero (rationalCompletion v)
  | none => inferInstanceAs (CharZero ℝ)
  | some q => inferInstanceAs (CharZero ℚ_[q.val])

abbrev rationalLocalClosure (v : RationalPlace) := AlgebraicClosure (rationalCompletion v)

abbrev rationalLocalGroup (v : RationalPlace) :=
  rationalLocalClosure v ≃ₐ[rationalCompletion v] rationalLocalClosure v

def rationalLocalAction (v : RationalPlace) :
    rationalLocalGroup v →* (rationalLocalClosure v ≃ₐ[ℚ] rationalLocalClosure v) where
  toFun g := g.restrictScalars ℚ
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

structure RationalLocalData where
  emb : ∀ v : RationalPlace, Ω →ₐ[ℚ] rationalLocalClosure v
  res : ∀ v : RationalPlace, rationalLocalGroup v →* Γ
  comm : ∀ v g x, emb v (res v g x) = rationalLocalAction v g (emb v x)

end
end Q484.Signed
