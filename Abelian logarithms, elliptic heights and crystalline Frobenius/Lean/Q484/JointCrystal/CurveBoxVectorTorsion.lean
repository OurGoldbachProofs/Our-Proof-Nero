import Mathlib

namespace Q484.JointCrystal

variable {K G A B : Type*} [Field K] [CharZero K]
    [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    (π : G →+ A) (κ : K →+ G)
    (inj : Function.Injective κ) (ex : ∀ x, π x = 0 ↔ ∃ t, κ t = x)

include inj ex in
theorem curveBoxVectorTorsion_unique {x y : G} (e : π x = π y)
    {n : ℕ} (hn : 0 < n) (h : n • (x-y) = 0) : x = y := by
  obtain ⟨t,ht⟩ := (ex (x-y)).mp (by rw [map_sub,e,sub_self])
  have hz : n • t = 0 := inj (by rw [map_nsmul,ht,h,map_zero])
  rw [nsmul_eq_mul] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  exact sub_eq_zero.mp (by rw [← ht,h0,map_zero])

include ex in
theorem curveBoxVectorTorsion_correct (x : G) (t : K) (n : ℕ)
    (hn : 0 < n) (ht : n • x = κ t) :
    π (x - κ (t / n)) = π x ∧ n • (x - κ (t / n)) = 0 := by
  have hκ := (ex (κ (t / n))).mpr ⟨_,rfl⟩
  constructor
  · rw [map_sub,hκ,sub_zero]
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have eq : (n : K) * (t / n) = t := by field_simp
    rw [smul_sub,ht,← map_nsmul,nsmul_eq_mul,eq,sub_self]

include inj ex in
theorem curveBoxVectorTorsion (onto : Function.Surjective π)
    (T : B →+ A) (ht : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) :
    ∃! T' : B →+ G, π.comp T' = T := by
  have lift (b : B) : ∃ x : G, π x = T b ∧ ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
    obtain ⟨u,hu⟩ := onto (T b)
    obtain ⟨n,hn,hb⟩ := ht b
    obtain ⟨t,et⟩ := (ex (n • u)).mp (by rw [map_nsmul,hu,← map_nsmul,hb,map_zero])
    obtain ⟨ep,ez⟩ := curveBoxVectorTorsion_correct π κ ex u t n hn et.symm
    exact ⟨_,ep.trans hu,n,hn,ez⟩
  choose f hf tors using lift
  have add (x y : B) : f (x+y) = f x + f y := by
    obtain ⟨n,hn,en⟩ := tors (x+y)
    obtain ⟨m,hm,em⟩ := tors x
    obtain ⟨k,hk,ek⟩ := tors y
    apply curveBoxVectorTorsion_unique π κ inj ex (by rw [hf,map_add,map_add,hf,hf])
      (Nat.mul_pos (Nat.mul_pos hm hk) hn)
    rw [smul_sub,smul_add,mul_smul _ _ (f (x+y)),en,smul_zero,
      Nat.mul_comm (m*k) n,mul_smul n (m*k) (f x),mul_smul n (m*k) (f y),mul_smul m k (f y),ek,
      Nat.mul_comm m k,mul_smul k m,em]
    simp
  let L : B →+ G := {
    toFun := f
    map_zero' := by
      have h := add 0 0
      rw [zero_add] at h
      exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← h,add_zero])
    map_add' := add }
  refine ⟨L,AddMonoidHom.ext hf,?_⟩
  intro M hM
  ext b
  obtain ⟨n,hn,en⟩ := ht b
  apply curveBoxVectorTorsion_unique π κ inj ex
    ((DFunLike.congr_fun hM b).trans (hf b).symm) hn
  change n • (M b - L b) = 0
  rw [smul_sub,← map_nsmul M,← map_nsmul L,en,map_zero,map_zero,sub_self]

end Q484.JointCrystal



