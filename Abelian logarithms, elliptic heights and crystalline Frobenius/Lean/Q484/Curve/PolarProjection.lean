import Q484.Curve.PoincareProjector

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev ACField := AlgebraicClosure ℚ

private theorem end_nsmul_eval (A : AbelianVariety ℚ)
    (q : endRing A ACField) (x : A.pointsOver ACField) (n : ℕ) :
    (n • q).val x = n • q.val x := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact congrArg (fun y => y + q.val x) ih

theorem polar_projection_of_nonannihilation (A : AbelianVariety ℚ)
    (milne : A.MilneFiniteFlat) (H : AddSubgroup (A.pointsOver ACField))
    (ht : H ≠ ⊤) (n : ℕ) (q : endRing A ACField) (hn : 0 < n)
    (image : ∀ x, q.val x ∈ H) (restriction : ∀ x ∈ H, q.val x = n • x)
    (nonzero : ∃ x ∈ H, n • x ≠ 0) :
    q * q = n • q ∧ q ≠ 0 ∧ q ≠ n • (1 : endRing A ACField) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact (restriction _ (image x)).trans (end_nsmul_eval A q x n).symm
  · obtain ⟨x, hx, h⟩ := nonzero
    intro hq
    apply h
    rw [← restriction x hx, hq]
    rfl
  · intro hq
    apply ht
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := A.milne_surjective_over ACField milne n hn x
    have h := image y
    rw [hq, end_nsmul_eval] at h
    exact hy ▸ (show n • y ∈ H from h)

theorem polar_projection_integral (A : AbelianVariety ℚ)
    (milne : A.MilneFiniteFlat) (H : AddSubgroup (A.pointsOver ACField))
    (hb : H ≠ ⊥) (ht : H ≠ ⊤)
    (model : ∃ C : AbelianVariety ACField, C.MilneFiniteFlat ∧ Nonempty (C.points ≃+ H))
    (projection : ∃ (n : ℕ) (q : endRing A ACField), 0 < n ∧
      (∀ x, q.val x ∈ H) ∧ ∀ x ∈ H, q.val x = n • x) :
    ∃ (n : ℕ) (q : endRing A ACField), 0 < n ∧ q * q = n • q ∧
      q ≠ 0 ∧ q ≠ n • (1 : endRing A ACField) := by
  obtain ⟨C, hc, ⟨e⟩⟩ := model
  obtain ⟨n, q, hn, image, restriction⟩ := projection
  refine ⟨n, q, hn, polar_projection_of_nonannihilation A milne H ht n q hn image restriction ?_⟩
  obtain ⟨hf, hflat⟩ := hc n hn
  have := C.finite_flat_onto (C.multiplication n).left
  by_contra! h
  apply hb
  apply bot_unique
  intro x hx
  obtain ⟨y, hy⟩ := C.multiplication_surjective n (e.symm ⟨x, hx⟩)
  have he := congrArg e hy
  rw [map_nsmul, AddEquiv.apply_symm_apply] at he
  exact (congrArg H.subtype he).symm.trans ((map_nsmul H.subtype n (e y)).trans
    (h _ (e y).property))

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
theorem finite_of_multiplication_zero (A : AbelianVariety ℚ)
    (milne : A.MilneFiniteFlat) (H : AddSubgroup (A.pointsOver ACField))
    (n : ℕ) (hn : 0 < n) (hz : ∀ x ∈ H, n • x = 0) : Finite H := by
  obtain ⟨hf, _⟩ := milne n hn
  let π := pullback.snd (A.multiplication n).left (0 : A.pointsOver ACField).toMul.left
  let liftPoint (x : H) : Spec (.of ACField) ⟶
      pullback (A.multiplication n).left (0 : A.pointsOver ACField).toMul.left :=
    pullback.lift x.val.toMul.left (𝟙 _) (by
      rw [Category.id_comp]
      have he := A.multiplication_apply (n : ℤ) x.val
      rw [natCast_zsmul, hz _ x.property] at he
      exact congrArg (fun f => f.left) he)
  have hs (x : H) : liftPoint x ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  let z := IsLocalRing.closedPoint ACField
  have : IsFinite π := by unfold π; infer_instance
  let _ : Finite (π ⁻¹' {z}) := (π.finite_preimage_singleton z).to_subtype
  let ev : H → π ⁻¹' {z} := fun x => ⟨liftPoint x z, by
    change (liftPoint x ≫ π) z = z
    rw [hs]; rfl⟩
  apply Finite.of_injective ev
  intro x y he
  have eq := ext_of_apply_closedPoint_eq π (hs x) (hs y) (congrArg Subtype.val he)
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  simpa only [liftPoint, pullback.lift_fst] using
    congrArg (fun f => f ≫ pullback.fst (A.multiplication n).left
      (0 : A.pointsOver ACField).toMul.left) eq

theorem polar_projection_connected (A : AbelianVariety ℚ)
    (milne : A.MilneFiniteFlat) (H : AddSubgroup (A.pointsOver ACField))
    (hc : letI := baseTopology A ACField; IsConnected (H : Set (A.pointsOver ACField)))
    (hb : H ≠ ⊥) (ht : H ≠ ⊤)
    (projection : ∃ (n : ℕ) (q : endRing A ACField), 0 < n ∧
      (∀ x, q.val x ∈ H) ∧ ∀ x ∈ H, q.val x = n • x) :
    ∃ (n : ℕ) (q : endRing A ACField), 0 < n ∧ q * q = n • q ∧
      q ≠ 0 ∧ q ≠ n • (1 : endRing A ACField) := by
  obtain ⟨n, q, hn, image, restriction⟩ := projection
  refine ⟨n, q, hn, polar_projection_of_nonannihilation A milne H ht n q hn image restriction ?_⟩
  by_contra! h
  letI := baseTopology A ACField
  have := baseTopology_t1_of_injective A ACField (baseSupport_injective A ACField)
  have := finite_of_multiplication_zero A milne H n hn h
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp hc
  have hs : IsClopen ({0} : Set H) :=
    ⟨isClosed_singleton, isClosed_compl_iff.mp (Set.toFinite _).isClosed⟩
  have he := hs.eq_univ (Set.singleton_nonempty _)
  apply hb
  apply bot_unique
  intro x hx
  have hx' : (⟨x, hx⟩ : H) ∈ ({0} : Set H) := by rw [he]; exact Set.mem_univ _
  exact congrArg Subtype.val (show (⟨x,hx⟩ : H) = 0 from hx')

end
end Q484.Curve
