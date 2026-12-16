import Q473Plus.Lie.RepeatedBlock

namespace Q473Plus.Lie.Nearby
open Matrix
variable {V L I J : Type} [CommRing V] [Field L] [Algebra V L]

def CommonRepeated (X : J → Matrix I I L) : Prop :=
  ∀ i j, (∀ a, X a i j = 0) ∨
    ∃ k l, ∀ a, X a k l = X a i j ∧ X a i l = 0 ∧ X a k j = 0

theorem CommonRepeated.sum [Fintype J] {X : J → Matrix I I L}
    (h : CommonRepeated X) (c : J → L) : Repeated (∑ a, c a • X a) := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases h i j with hz | ⟨k,l,hr⟩
  · left
    simp [hz]
  right
  refine ⟨k,l,Finset.sum_congr rfl fun a _ => ?_,Finset.sum_eq_zero fun a _ => ?_,
    Finset.sum_eq_zero fun a _ => ?_⟩
  · rw [(hr a).1]
  · rw [(hr a).2.1,mul_zero]
  · rw [(hr a).2.2,mul_zero]

variable [IsDomain V] [IsFractionRing V L] [Fintype I] [DecidableEq I]

private theorem map_product (A B : Matrix I I V) :
    (A * B).map (algebraMap V L) =
      A.map (algebraMap V L) * B.map (algebraMap V L) := by
  ext i j
  simp [Matrix.mul_apply]

theorem block_change (δ : V) (P₀ Q₀ : Matrix I I L)
    (hp : ∀ i j, IsLocalization.IsInteger V (P₀ i j))
    (hq : ∀ i j, IsLocalization.IsInteger V (algebraMap V L δ * Q₀ i j))
    (inv : Q₀ * P₀ = 1) :
    ∃ P Q : Matrix I I V, Q * P = δ • (1 : Matrix I I V) ∧
      ∀ X : Matrix I I V, Repeated (P₀ * X.map (algebraMap V L) * Q₀) →
        Repeated (P * X * Q) := by
  have hp₁ : ∀ i j, ∃ a : V, algebraMap V L a = P₀ i j := hp
  have hq₁ : ∀ i j, ∃ a : V, algebraMap V L a = algebraMap V L δ * Q₀ i j := hq
  choose p hp' using hp₁
  choose q hq' using hq₁
  let P := Matrix.of p
  let Q := Matrix.of q
  have ep : P.map (algebraMap V L) = P₀ := Matrix.ext fun i j => hp' i j
  have eq : Q.map (algebraMap V L) = algebraMap V L δ • Q₀ :=
    Matrix.ext fun i j => hq' i j
  have inj := IsFractionRing.injective V L
  refine ⟨P,Q,?_,?_⟩
  · have e : (Q * P).map (algebraMap V L) = algebraMap V L δ • (1 : Matrix I I L) := by
      rw [map_product,eq,ep,smul_mul_assoc,inv]
    ext i j
    apply inj
    change (Q * P).map (algebraMap V L) i j = _
    rw [e]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  intro X h i j
  have e : (P * X * Q).map (algebraMap V L) =
      algebraMap V L δ • (P₀ * X.map (algebraMap V L) * Q₀) := by
    rw [map_product,map_product,ep,eq,mul_smul_comm]
  have entry (a b : I) : algebraMap V L ((P * X * Q) a b) =
      algebraMap V L δ * (P₀ * X.map (algebraMap V L) * Q₀) a b :=
    congrArg (fun M : Matrix I I L => M a b) e
  rcases h i j with hz | ⟨k,l,hr,hs,ht⟩
  · exact Or.inl (inj (by rw [entry,hz,mul_zero,map_zero]))
  exact Or.inr ⟨k,l,inj (by rw [entry,entry,hr]),inj (by rw [entry,hs,mul_zero,map_zero]),
    inj (by rw [entry,ht,mul_zero,map_zero])⟩

theorem block_combination [Fintype J] (P₀ Q₀ : Matrix I I L)
    (X : J → Matrix I I V)
    (h : CommonRepeated (fun a => P₀ * (X a).map (algebraMap V L) * Q₀))
    (c : J → V) :
    Repeated (P₀ * (∑ a, c a • X a).map (algebraMap V L) * Q₀) := by
  have e : (∑ a, c a • X a).map (algebraMap V L) =
      ∑ a, algebraMap V L (c a) • (X a).map (algebraMap V L) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
  rw [e,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc]
  exact h.sum (fun a => algebraMap V L (c a))

end Q473Plus.Lie.Nearby
