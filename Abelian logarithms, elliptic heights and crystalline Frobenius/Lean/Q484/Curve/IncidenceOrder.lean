import Q484.Curve.PivotRows
import Q484.Curve.Compression

namespace Q484.Curve
open Module
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

noncomputable def curveRowExtension {α β : Type*} (e : α ≃ β)
    (W : Submodule K (α → K)) : Submodule L (β → L) :=
  Submodule.span L (Set.range (fun z : W => fun j => algebraMap K L (z.val (e.symm j))))

theorem curve_extension_rank {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (W : Submodule K (α → K)) :
    finrank L (curveRowExtension (L := L) e W) = finrank K W := by
  classical
  let b := Module.finBasis K W
  let M : Matrix β (Fin (finrank K W)) K :=
    Matrix.of fun j i => (b i).val (e.symm j)
  let g : W →ₗ[K] (β → K) :=
    { toFun := fun z j => z.val (e.symm j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hg : Function.Injective g := by
    intro z y h
    apply Subtype.ext
    funext j
    have he : z.val (e.symm (e j)) = y.val (e.symm (e j)) := congrFun h (e j)
    simpa using he
  have hi : LinearIndependent K M.col := b.linearIndependent.map' g
    (LinearMap.ker_eq_bot.mpr hg)
  have hr : M.rank = finrank K W := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hi, Fintype.card_fin]
  let N := M.map (algebraMap K L)
  have he : curveRowExtension (L := L) e W = Submodule.span L (Set.range N.col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      have hz : (fun j => algebraMap K L (z.val (e.symm j))) =
          ∑ i, algebraMap K L (b.repr z i) • N.col i := by
        funext j
        change algebraMap K L (z.val (e.symm j)) = _
        have he : z.val (e.symm j) = ∑ i, b.repr z i * (b i).val (e.symm j) := by
          have hh := congrArg (fun w : W => w.val (e.symm j)) (b.sum_repr z)
          simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] using hh.symm
        rw [he, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => map_mul (algebraMap K L) _ _
      change (fun j => algebraMap K L (z.val (e.symm j))) ∈ Submodule.span L (Set.range N.col)
      rw [hz]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, rfl⟩
  rw [he, ← Matrix.rank_eq_finrank_span_cols]
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width N
  obtain ⟨A, C, hAC⟩ := (le_rank_iff_compression M _).mp hr.ge
  apply (le_rank_iff_compression N _).mpr
  let f := algebraMap K L
  refine ⟨A.map f, C.map f, ?_⟩
  have hn : f (A * M * C).det ≠ 0 := (map_ne_zero_iff f f.injective).mpr hAC
  rw [RingHom.map_det] at hn
  have he : (A * M * C).map f = A.map f * N * C.map f := by
    ext i j
    simp [Matrix.mul_apply, N, f]
  rw [← he]
  exact hn

variable [Fintype ι]

/-- Transfer the two incidences independently. The derivative space by
itself need not descend after a change of local parameter. -/
theorem curve_incidence_order {E : Type*} [AddCommGroup E] [Module L E] [CharZero L]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (a : ι → ℕ) (P S T : ∀ j, Submodule L (Fin (a j) → L))
    (hS : differentialCoeffs c 0 ∈ V → ∀ j, S j ≤ P j)
    (hT : differentialCoeffs c 1 ∈ V → ∀ j, T j ≤ P j)
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (W J : ∀ j, Submodule K ((Fin (r j) ⊕ Fin (a j - r j)) → K))
    (hW : ∀ j, S j = curveRowExtension (e j) (W j))
    (hJ : ∀ j, S j ⊔ T j = curveRowExtension (e j) (J j))
    (i : ι) (hi : finrank L (P i) < a i)
    (A : (Fin (a i) → F) →ₗ[F] K) (hinj : Function.Injective A)
    (D : Derivation F K K) (hconst : ∀ z, D z = 0 → ∃ b : F, z = algebraMap F K b)
    (t u v : L) (ht : t ≠ 0) (hu : u ≠ 0)
    (hval : (fun j => t * algebraMap K L (A (Pi.single j 1))) ∈ S i)
    (hder : (fun j => u * algebraMap K L (D (A (Pi.single j 1))) +
      v * algebraMap K L (A (Pi.single j 1))) ∈ T i) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, finrank K (W j) * (a j - r j) → ExactIntegralOrder V c 1) := by
  have hg : ∀ U : ∀ j, Submodule L (Fin (a j) → L),
      (U = S ∨ U = fun j => S j ⊔ T j) → (∀ j, U j ≤ P j) →
      DominantCurveIncidence (fun j => finrank L (P j)) a (fun j => finrank L (U j)) := by
    intro U hU hsub
    obtain ⟨B, hb⟩ : ∃ B : ∀ j, Submodule K ((Fin (r j) ⊕ Fin (a j - r j)) → K),
        ∀ j, U j = curveRowExtension (e j) (B j) := by
      rcases hU with rfl | rfl
      · exact ⟨W, hW⟩
      · exact ⟨J, hJ⟩
    have hd (j) : finrank L (U j) = finrank K (B j) := by
      rw [hb j]
      exact curve_extension_rank _ _
    simp only [hr, hd]
    apply curve_arbitrary_incidence r a x hx hk B
    intro j z hz q
    have hm : (fun l => algebraMap K L (z ((e j).symm l))) ∈ U j := by
      rw [hb]
      exact Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hgraph j _ (hsub j hm) q
  have h := jet_order_of_pullback V c hzero P S T hS hT hg i hi A hinj D hconst
    (algebraMap K L) t u v ht hu hval hder
  have hd (j) : finrank L (S j) = finrank K (W j) := by
    rw [hW j]
    exact curve_extension_rank _ _
  simpa only [hd, hr] using h

end Q484.Curve
