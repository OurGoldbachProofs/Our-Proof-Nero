import Slice
import Dyadic
import MixWeights
import Coefficients

namespace E949
variable {ι : Type} {U S : Set (ι → ℚ)} {p x y : ι → ℚ}

/-- Convex combinations of finitely many points with nonnegative dyadic
coefficients of total mass one, using a common power-of-two denominator. -/
def dyHull (A : Set (ι → ℚ)) : Set (ι → ℚ) :=
  {z | ∃ (n : ℕ) (J : Type) (_ : Fintype J) (w : J → ℕ) (v : J → ι → ℚ),
    (∑ j, w j) = 2 ^ n ∧ (∀ j, v j ∈ A) ∧
    z = fun i => ∑ j, ((w j : ℚ) / 2 ^ n) * v j i}

theorem dyHull_mix : x ∈ dyHull (insert p U) ↔ ∃ a, Mix p U x a := by
  constructor
  · rintro ⟨n,J,inst,w,v,hw,hv,rfl⟩
    letI : Fintype J := inst
    exact mix_of_weights n w hw v hv
  · rintro ⟨_,h⟩
    exact h.weights

namespace Ranked
variable {α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α)

/-- R001 Lemma 1, with the sign choice, both expansions, and the precise
support identity. Only the first of the two exclusions on p is needed. -/
theorem lemma_one [Fintype U] {j : ι} (rule : MidRule ht pairRank S)
    (sym : ∀ v ∈ S, -v ∈ S) (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (hj : p j ≠ 0) (small : rank ht pairRank (active U) < ht j)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ S) (neg : p ∉ S)
    (hx : x ∈ dyHull (insert p U)) (hy : y ∈ dyHull (insert p U)) (hd : x-y ∈ S) :
    ∃ d ∈ S, ∃ c : ℚ, ∃ γ : U → ℚ,
      (d = x-y ∨ d = y-x) ∧ 0 < c ∧ c < 1 ∧
      (∀ i ∉ active U, d i = c * p i) ∧
      (∀ i, (d i = 0 ∧ ∀ u ∈ U, (p+u) i = 0) ↔
        (p i = 0 ∧ ∀ u ∈ U, u i = 0)) ∧
      (∑ u, γ u) = -c ∧
      (∀ i, d i = c*p i + ∑ u, γ u * u.val i) ∧
      (∀ i, d i = 2*c*p i + ∑ u, γ u * (p+u.val) i) := by
  obtain ⟨a,ha⟩ := dyHull_mix.mp hx
  obtain ⟨b,hb⟩ := dyHull_mix.mp hy
  obtain ⟨d,hs,c,orient,pos,lt,out,eq⟩ :=
    ordered_witness ht pairRank rule sym free hj small hu hp neg ha hb hd
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨γ,hγ⟩ := difference_coefficients ha hb
    exact ⟨_,hs,_,γ,Or.inl rfl,pos,lt,out,eq,hγ⟩
  · obtain ⟨γ,hγ⟩ := difference_coefficients hb ha
    exact ⟨_,hs,_,γ,Or.inr rfl,pos,lt,out,eq,hγ⟩

#print axioms dyHull_mix
#print axioms lemma_one
end Ranked
end E949
