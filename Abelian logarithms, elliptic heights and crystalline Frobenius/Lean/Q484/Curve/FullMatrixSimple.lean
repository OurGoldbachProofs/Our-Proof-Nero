import Mathlib

namespace Q484.Curve
open Polynomial
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem matrixLine (A B : Mat) (h : ∀ m : ℕ, (A + m • B).det = 0) (z : ℂ) :
    (A + z • B).det = 0 := by
  let M : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => C (A i j) + X * C (B i j)
  have he (t : ℂ) : M.det.eval t = (A + t • B).det := by
    change (evalRingHom t) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply,M]
    exact mul_comm _ _
  have hz : M.det = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun m : ℕ => (m : ℂ)) := Nat.cast_injective
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨m,rfl⟩
    change M.det.eval (m : ℂ) = (0 : ℂ[X]).eval (m : ℂ)
    rw [he,Nat.cast_smul_eq_nsmul,h,eval_zero]
  rw [← he,hz,eval_zero]

private theorem matrixSpanDet (V : Set Mat) (h0 : (0 : Mat) ∈ V)
    (ha : ∀ x ∈ V, ∀ y ∈ V, x + y ∈ V)
    (h : ∀ x ∈ V, x.det = 0) (x : Mat) (hx : x ∈ Submodule.span ℂ V) :
    x.det = 0 := by
  suffices ∀ z : Mat, (∀ v ∈ V, (z + v).det = 0) → ∀ t : ℂ, (z + t • x).det = 0 by
    simpa using this 0 (by simpa using h) 1
  induction hx using Submodule.span_induction with
  | mem v hv =>
    intro z hz t
    apply matrixLine
    intro m
    apply hz
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [succ_nsmul]; exact ha _ ih _ hv
  | zero =>
    intro z hz t
    simpa using hz 0 h0
  | add x y _ _ ih jh =>
    intro z hz t
    rw [smul_add,← add_assoc]
    apply jh
    intro v hv
    rw [add_right_comm]
    exact ih _ (fun w hw => by rw [add_assoc]; exact hz _ (ha _ hv _ hw)) t
  | smul r x _ ih =>
    intro z hz t
    rw [smul_smul]
    exact ih z hz _

variable (S : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℂ))
private theorem matrixFullSpan [NeZero n] (h : Submodule.span ℂ (↑S : Set (Matrix (Fin n) (Fin n) ℂ)) = ⊤)
    (I : TwoSidedIdeal S) (hne : I ≠ ⊥) :
    (1 : Mat) ∈ Submodule.span ℂ ((fun x : S => x.val) '' (I : Set S)) := by
  let V := (fun x : S => x.val) '' (I : Set S)
  let W := Submodule.span ℂ V
  have hl (x : Mat) (hx : x ∈ S) (y : Mat) (hy : y ∈ W) : x * y ∈ W := by
    change y ∈ Submodule.span ℂ V at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,hw,rfl⟩ := hv
      exact Submodule.subset_span ⟨(⟨x,hx⟩ : S) * w,I.mul_mem_left _ _ hw,rfl⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact W.smul_mem r hu
  have hr (x : Mat) (hx : x ∈ S) (y : Mat) (hy : y ∈ W) : y * x ∈ W := by
    change y ∈ Submodule.span ℂ V at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,hw,rfl⟩ := hv
      exact Submodule.subset_span ⟨w * (⟨x,hx⟩ : S),I.mul_mem_right _ _ hw,rfl⟩
    | zero => rw [zero_mul]; exact W.zero_mem
    | add u v _ _ hu hv => rw [add_mul]; exact W.add_mem hu hv
    | smul r u _ hu => rw [smul_mul_assoc]; exact W.smul_mem r hu
  have full (x : Mat) : x ∈ Submodule.span ℂ (↑S : Set (Matrix (Fin n) (Fin n) ℂ)) := by rw [h]; trivial
  have left {x y : Mat} (hy : y ∈ W) : x * y ∈ W := by
    induction full x using Submodule.span_induction with
    | mem u hu => exact hl u hu y hy
    | zero => rw [zero_mul]; exact W.zero_mem
    | add u v _ _ hu hv => rw [add_mul]; exact W.add_mem hu hv
    | smul r u _ hu => rw [smul_mul_assoc]; exact W.smul_mem r hu
  have right {x y : Mat} (hx : x ∈ W) : x * y ∈ W := by
    induction full y using Submodule.span_induction with
    | mem u hu => exact hr u hu x hx
    | zero => rw [mul_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact W.smul_mem r hu
  let J := TwoSidedIdeal.mk' (W : Set Mat) W.zero_mem
    (fun h k => W.add_mem h k) (fun h => W.neg_mem h) left right
  have hj (x : Mat) : x ∈ J ↔ x ∈ W := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  obtain ⟨x,hx,hx0 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hne : ⊥ < I)
  have hJ : J ≠ ⊥ := by
    intro e
    have hxJ : x.val ∈ J := (hj _).mpr (Submodule.subset_span ⟨x,hx,rfl⟩)
    rw [e] at hxJ
    exact hx0 (Subtype.ext hxJ)
  exact (hj _).mp (J.one_mem_iff.mpr ((eq_bot_or_eq_top J).resolve_left hJ))

theorem fullMatrixSimple [NeZero n] [FiniteDimensional ℚ S]
    (h : Submodule.span ℂ (↑S : Set (Matrix (Fin n) (Fin n) ℂ)) = ⊤) : IsSimpleRing S := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left,← I.one_mem_iff]
  intro hne
  by_contra h1
  have hz (x : S) (hx : x ∈ I) : x.val.det = 0 := by
    by_contra hdet
    have hu : IsUnit x.val := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hi : Function.Injective (LinearMap.mul ℚ S x) := by
      intro y z he
      exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val he))
    obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
    change x * y = 1 at hy
    apply h1
    rw [← hy]
    exact I.mul_mem_right _ _ hx
  have he := matrixSpanDet ((fun x : S => x.val) '' (I : Set S))
    ⟨0,I.zero_mem,rfl⟩ (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨x+y,I.add_mem hx hy,rfl⟩) (by
      rintro _ ⟨x,hx,rfl⟩
      exact hz x hx) 1 (matrixFullSpan S h I hne)
  simpa using he

end Q484.Curve
