import Q484.Curve.StackedJet

namespace Q484.Curve
open MvPolynomial
variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]

set_option maxHeartbeats 1400000 in
private theorem recoverGeneric [Finite ι] {x y : ι → L} (hx : AlgebraicIndependent F x)
    (h : ∀ i, x i ∈ IntermediateField.adjoin F (Set.range y)) :
    AlgebraicIndependent F y := by
  let E := IntermediateField.adjoin F (Set.range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin F (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin F (Set.range v)).map E.val := by
      rw [he]; exact a.property
    obtain ⟨b,hb,hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a,hb⟩ : IntermediateField.adjoin F (Set.range v))
  let z : ι → E := fun i => ⟨x i,h i⟩
  have hz : AlgebraicIndependent F z := AlgebraicIndependent.of_comp (x := z) E.val hx
  have hv : AlgebraicIndependent F v :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F v
      hz.lift_cardinalMk_le_trdeg).1
  exact hv.map' (f := E.val) E.val.injective

private theorem pivotUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (h : AlgebraicIndependent F (fun s : Fin n × Fin n => M s.1 s.2)) :
    IsUnit M.det := by
  let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F) :=
    Matrix.of fun i j => X (i,j)
  have evalDet (N : Matrix (Fin n) (Fin n) L) :
      aeval (fun s : Fin n × Fin n => N s.1 s.2) Xmat.det = N.det := by
    let f := (aeval (R := F) (fun s : Fin n × Fin n => N s.1 s.2)).toRingHom
    change f Xmat.det = _
    rw [RingHom.map_det]
    change (Xmat.map f).det = _
    congr 1
    ext i j
    simp [Xmat,f]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he : Xmat.det = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp h) (by rw [evalDet M,hz,map_zero])
  have ho := evalDet (1 : Matrix (Fin n) (Fin n) L)
  simp [he] at ho

theorem stackedGraph [Finite ι] (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2)) :
    ∃ x : (Σ j, Fin (r j) × Fin (a j - r j)) → L, AlgebraicIndependent F x ∧
      ∀ j z, z ∈ Submodule.span L (Set.range fun i => M j i) → ∀ q,
        z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j,t,q⟩ := by
  classical
  let U := fun j => (M j).submatrix id (fun i => e j (.inl i))
  let V := fun j => (M j).submatrix id (fun i => e j (.inr i))
  let G := fun j => (U j)⁻¹ * V j
  have unit (j) : IsUnit (U j).det := by
    apply pivotUnit (F := F)
    exact h.comp (fun s : Fin (r j) × Fin (r j) => ⟨j,s.1,e j (.inl s.2)⟩)
      (by rintro ⟨i,t⟩ ⟨k,u⟩ he; simpa using he)
  have recG (j) (i : Fin (r j)) (q : Fin (a j - r j)) :
      M j i (e j (.inr q)) = ∑ t, M j i (e j (.inl t)) * G j t q := by
    exact congrArg (fun N => N i q) (Matrix.mul_nonsing_inv_cancel_left (U j) (V j) (unit j)).symm
  let y : (Σ j, Fin (r j) × Fin (a j)) → L := fun s =>
    Sum.elim (U s.1 s.2.1) (G s.1 s.2.1) ((e s.1).symm s.2.2)
  let E := IntermediateField.adjoin F (Set.range y)
  have left (j) (i t : Fin (r j)) : M j i (e j (.inl t)) ∈ E := by
    apply IntermediateField.subset_adjoin
    exact ⟨⟨j,i,e j (.inl t)⟩, by simp [y,U]⟩
  have hy : AlgebraicIndependent F y := by
    apply recoverGeneric h
    rintro ⟨j,i,b⟩
    change M j i b ∈ E
    obtain ⟨t|q,rfl⟩ := (e j).surjective b
    · exact left j i t
    · rw [recG]
      apply sum_mem
      intro t _
      apply E.mul_mem (left j i t)
      apply IntermediateField.subset_adjoin
      exact ⟨⟨j,t,e j (.inr q)⟩, by simp [y]⟩
  refine ⟨fun s => G s.1 s.2.1 s.2.2, ?_, ?_⟩
  · let f : (Σ j, Fin (r j) × Fin (a j - r j)) → (Σ j, Fin (r j) × Fin (a j)) :=
      fun s => ⟨s.1,s.2.1,e s.1 (.inr s.2.2)⟩
    have hf : Function.Injective f := by
      rintro ⟨j,i,q⟩ ⟨k,t,u⟩ he
      have hj : j = k := congrArg Sigma.fst he
      subst k
      simpa [f] using he
    simpa [Function.comp_def,y,f] using hy.comp f hf
  · intro j z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact recG j i
    | zero => simp
    | add x y _ _ hx hy =>
      intro q
      simp only [Pi.add_apply, hx q, hy q, add_mul, Finset.sum_add_distrib]
    | smul c x _ hx =>
      intro q
      simp only [Pi.smul_apply, smul_eq_mul, hx q, Finset.mul_sum, mul_assoc]

theorem stackedRowDimension [Finite ι] (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2)) (j : ι) :
    Module.finrank L (Submodule.span L (Set.range fun i => M j i)) = r j := by
  let U := (M j).submatrix id (fun i => e j (.inl i))
  have hu : IsUnit U.det := by
    apply pivotUnit (F := F)
    exact h.comp (fun s : Fin (r j) × Fin (r j) => ⟨j,s.1,e j (.inl s.2)⟩)
      (by rintro ⟨i,t⟩ ⟨k,u⟩ he; simpa using he)
  let q : (Fin (a j) → L) →ₗ[L] (Fin (r j) → L) :=
    { toFun := fun z i => z (e j (.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : LinearIndependent L (fun i => M j i) :=
    LinearIndependent.of_comp q (Matrix.linearIndependent_rows_of_det_ne_zero hu.ne_zero)
  rw [finrank_span_eq_card hi, Fintype.card_fin]

end Q484.Curve
