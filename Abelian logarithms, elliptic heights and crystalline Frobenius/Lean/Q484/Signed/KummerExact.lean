import Q484.Signed.KummerDivision
import Q484.Signed.KummerCompatible

namespace Q484.Signed.KummerDivision
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G M P E : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] [AddCommGroup P] [AddCommGroup E] [DistribMulAction G E]
    {S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range)}
    (D : KummerDivision p G M P E S)

def push : S →+ ((G → E) ⧸ (signedCoboundary G E).range) :=
  let t : (G → M) →+ (G → E) :=
    { toFun := fun c g => D.tors (c g)
      map_zero' := by ext g; simp
      map_add' := by intros; ext g; simp }
  (QuotientAddGroup.map (signedCoboundary G M).range (signedCoboundary G E).range t
    (by
      rintro _ ⟨m, rfl⟩
      refine ⟨D.tors m, ?_⟩
      funext g
      change g • D.tors m - D.tors m = D.tors (g • m - m)
      rw [map_sub, D.equivariant])).comp S.subtype

theorem push_zero_iff (s : S) (c : G → M) (hc : s.val = QuotientAddGroup.mk c) :
    D.push s = 0 ↔ ∃ y : E, ∀ g : G, D.tors (c g) = g • y - y := by
  have he : D.push s = QuotientAddGroup.mk (fun g => D.tors (c g)) := by
    obtain ⟨z, hz⟩ := s
    change z = _ at hc
    subst z
    rfl
  rw [he, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, fun g => congrFun hy.symm g⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, funext fun g => (hy g).symm⟩

theorem tensor_zero (x : P) (n : ℕ) (y : E) (c : G → M)
    (hy : p ^ n • y = D.point x) (hc : ∀ g : G, D.tors (c g) = g • y - y)
    (hz : (QuotientAddGroup.mk c : (G → M) ⧸ (signedCoboundary G M).range) = 0) :
    x ⊗ₜ[ℤ] kummerFraction p n = 0 := by
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  obtain ⟨z, hz'⟩ := (D.rational (y - D.tors m)).mpr (by
    intro g
    have h : g • m - m = c g := congrFun hm g
    have he := hc g
    rw [← h, map_sub, D.equivariant] at he
    rw [smul_sub]
    calc
      _ = (g • y - y) - (g • D.tors m - D.tors m) + (y - D.tors m) := by abel
      _ = _ := by rw [he, sub_self, zero_add])
  obtain ⟨k, hk⟩ := (D.primary (D.tors m)).mp ⟨m, rfl⟩
  have h : p ^ k • x = p ^ (n+k) • z := by
    apply D.point_inj
    rw [map_nsmul, map_nsmul, hz', ← hy, pow_add, mul_smul, smul_sub, hk, sub_zero,
      smul_comm (p ^ k) (p ^ n)]
  have raise (l : ℕ) : x ⊗ₜ[ℤ] kummerFraction p n =
      (p ^ l • x) ⊗ₜ[ℤ] kummerFraction p (n+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ih, pow_succ', mul_smul, Nat.add_succ, TensorProduct.smul_tmul p (p ^ l • x),
        kummerFraction_succ]
  rw [raise k, h, TensorProduct.smul_tmul, ← kummerFraction_order p (n+k),
    addOrderOf_nsmul_eq_zero, TensorProduct.tmul_zero]

theorem rational_multiple (s : S) (c : G → M) (hc : s.val = QuotientAddGroup.mk c)
    (y : E) (hy : ∀ g : G, D.tors (c g) = g • y - y)
    (ht : ∃ n : ℕ, p ^ n • s = 0) :
    ∃ (n : ℕ) (x : P), p ^ n • y = D.point x := by
  obtain ⟨l, hl⟩ := ht
  have hz : (QuotientAddGroup.mk' (signedCoboundary G M).range) (p ^ l • c) = 0 := by
    rw [map_nsmul]
    change p ^ l • (QuotientAddGroup.mk c : (G → M) ⧸ (signedCoboundary G M).range) = 0
    rw [← hc]
    exact congrArg Subtype.val hl
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  obtain ⟨k, hk⟩ := (D.primary (D.tors m)).mp ⟨m, rfl⟩
  refine ⟨k+l, ?_⟩
  suffices h : p ^ (k+l) • y ∈ D.point.range by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx.symm⟩
  apply (D.rational _).mpr
  intro g
  have hm' : g • m - m = p ^ l • c g := congrFun hm g
  have h : p ^ k • D.tors (g • m - m) = p ^ k • D.tors (p ^ l • c g) :=
    congrArg (fun a => p ^ k • D.tors a) hm'
  rw [map_sub, D.equivariant, smul_sub, smul_comm (p ^ k) g, hk, smul_zero, sub_self,
    map_nsmul, hy, ← mul_smul, ← pow_add, smul_sub, smul_comm (p ^ (k+l)) g] at h
  exact sub_eq_zero.mp h.symm

theorem exact_image (htS : ∀ s : S, ∃ n : ℕ, p ^ n • s = 0) :
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ S, Function.Injective f ∧
      Function.Exact f D.push.rangeRestrict ∧ Function.Surjective D.push.rangeRestrict := by
  obtain ⟨d, hz, hs, hd⟩ := D.compatible_classes
  obtain ⟨f, hf⟩ := kummerCompatible p d hz hs
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b hab
    have h : f (a-b) = 0 := by rw [map_sub, hab, sub_self]
    apply sub_eq_zero.mp
    obtain ⟨x, n, he⟩ := kummerTensorFraction p (a-b)
    rw [he, hf] at h
    obtain ⟨y, c, hy, hc⟩ := D.lift_cocycle n x
    rw [he]
    apply D.tensor_zero x n y c hy hc
    rw [← hd n x y c hy hc, h]
    rfl
  · intro s
    constructor
    · intro h
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (signedCoboundary G M).range s.val
      obtain ⟨y, hy⟩ := (D.push_zero_iff s c hc.symm).mp (congrArg Subtype.val h)
      obtain ⟨n, x, hx⟩ := D.rational_multiple s c hc.symm y hy (htS s)
      refine ⟨x ⊗ₜ[ℤ] kummerFraction p n, ?_⟩
      rw [hf]
      exact Subtype.ext ((hd n x y c hx hy).trans hc)
    · rintro ⟨u, rfl⟩
      obtain ⟨x, n, rfl⟩ := kummerTensorFraction p u
      obtain ⟨y, c, hy, hc⟩ := D.lift_cocycle n x
      rw [hf]
      exact Subtype.ext ((D.push_zero_iff _ c (hd n x y c hy hc)).mpr ⟨y, hc⟩)
  · rintro ⟨s, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

end Q484.Signed.KummerDivision
