import Q473Plus.Surface.ChartOperator

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem scaled_chart_depth (D c a b v w e f q : ℤ_[p]) (L j k : ℕ)
    (hj : k+4*L ≤ j)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (M : Matrix (Fin 4) (Fin 4) ℤ_[p]) (hM : M ∈ scaledF D ((p : ℤ_[p])^L) c a b p j) :
    ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N ∧
      chartOperator F ((p : ℤ_[p])^k • N) = rationalOperator p M := by
  let E := symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq
  obtain ⟨A,hA,eq⟩ := hM
  change (p : ℤ_[p])^j • A = M at eq
  let X := (p : ℤ_[p])^(j-k) • A
  have hx : X ∈ scaledF D ((p : ℤ_[p])^L) c a b p (j-k) := ⟨A,hA,rfl⟩
  have depth : 4*L ≤ j-k := by omega
  have h := scaled_preserves D c a b p v w L (j-k) depth hx
  let N := frameAction E X h
  refine ⟨N,⟨0,?_⟩,?_⟩
  · intro Y Z
    rw [zero_mul]
    exact scaled_frame_lie D c a b p v w e f q L (j-k) depth (NeZero.ne _) he hf hq hx Y Z
  · apply chartOperator_eq E F hF
    intro Y
    have eM : M = (p : ℤ_[p])^k • X := by
      unfold X
      rw [smul_smul,← pow_add,Nat.add_sub_of_le (by omega : k ≤ j),eq]
    rw [eM,smul_mulVec,LinearMap.smul_apply,map_smul]
    change _ = (p : ℤ_[p])^k • (E (frameAction E X h Y)).val
    rw [frameAction_eq]

theorem scalar_chart_depth {D t v w : ℤ_[p]}
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D t v w)
    (F : (SurfaceEnd p)ˣ) (hF : ∀ X, F.val (rationalVector p X) = rationalVector p (E X).val)
    (j k : ℕ) (hk : k ≤ j) (s : ℤ_[p]) :
    ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N ∧
      chartOperator F ((p : ℤ_[p])^k • N) = ((p : ℤ_[p])^j*s) • (1 : SurfaceEnd p) := by
  let r := (p : ℤ_[p])^(j-k)*s
  refine ⟨r • LinearMap.id,⟨2*r,?_⟩,?_⟩
  · intro X Y
    simp [standardPair]
    ring
  · have eq : (p : ℤ_[p])^k*r = (p : ℤ_[p])^j*s := by
      unfold r
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
    rw [← rationalOperator_one p,← map_smul]
    apply chartOperator_eq E F hF
    intro X
    rw [smul_mulVec,one_mulVec,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply,
      smul_smul,eq,map_smul]
    rfl

end Q473Plus.Surface
