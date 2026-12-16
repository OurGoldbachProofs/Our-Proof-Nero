import Q484.Curve.IncidenceDim

namespace Q484.Curve
open Module
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Select standard coordinates whose classes form a basis modulo W.
Each coordinate then has a canonical correction supported on the selection. -/
theorem curve_pivot_rows {r : ℕ} (W : Submodule K (Fin r → K)) :
    ∃ f : Fin (r - finrank K W) → Fin r, ∀ p : Fin r,
      ∃ w : Fin (r - finrank K W) → K,
        (fun t => (Pi.single p (1 : K) : Fin r → K) t -
          ∑ l, w l * (Pi.single (f l) (1 : K) : Fin r → K) t) ∈ W := by
  classical
  let e := Pi.basisFun K (Fin r)
  let v := fun p => W.mkQ (e p)
  have hv : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (W.mkQ ∘ ⇑e)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr W.mkQ_surjective]
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K v
  let : Fintype ι := Fintype.ofInjective a ha
  let b := Basis.mk hi (hs.trans hv).ge
  have hc : Fintype.card ι = r - finrank K W := by
    have he := W.finrank_quotient_add_finrank
    rw [finrank_eq_card_basis b] at he
    simp only [Module.finrank_pi, Fintype.card_fin] at he
    omega
  let d := Fintype.equivFinOfCardEq hc
  let B := b.reindex d
  refine ⟨a ∘ d.symm, fun p => ⟨fun l => B.repr (v p) l, ?_⟩⟩
  have hb (l) : B l = W.mkQ (e (a (d.symm l))) := by
    simp [B, b, v]
  have hm : e p - ∑ l, B.repr (v p) l • e (a (d.symm l)) ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (e p - ∑ l, B.repr (v p) l • e (a (d.symm l))) = 0
    rw [map_sub, map_sum]
    simp only [map_smul, ← hb, B.sum_repr, v, sub_self]
  convert hm using 1
  funext t
  simp [e, Finset.sum_apply]

variable {F ι : Type*} [Field F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] [Fintype ι]

/-- The function field row space is projected to the first r
coordinates. Every projected row lifts to a row of the graph. -/
theorem curve_projected_incidence (r a : ι → ℕ)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (W : ∀ j, Submodule K (Fin (r j) → K))
    (hrow : ∀ j z, z ∈ W j → ∃ b : Fin (a j - r j) → K, ∀ q,
      algebraMap K L (b q) = ∑ t, algebraMap K L (z t) * x ⟨j, t, q⟩) :
    DominantCurveIncidence r a (fun j => finrank K (W j)) := by
  classical
  choose f hf using fun j => curve_pivot_rows (W j)
  let G (j : ι) : Submodule L ((Fin (r j) ⊕ Fin (a j - r j)) → L) :=
    { carrier := {z | ∀ q, z (.inr q) = ∑ t, z (.inl t) * x ⟨j, t, q⟩}
      zero_mem' := by intro q; simp
      add_mem' := by
        intro z y hz hy q
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hz q, hy q]
      smul_mem' := by
        intro c z hz q
        simp only [Pi.smul_apply, smul_eq_mul, hz q, Finset.mul_sum, mul_assoc] }
  refine curve_graph_incidence r a _ (fun j => by simpa using (W j).finrank_le)
    x hx hk f G (fun _ _ h => h) ?_
  intro j p
  obtain ⟨w, hw⟩ := hf j p
  obtain ⟨b, hb⟩ := hrow j _ hw
  refine ⟨b, w, ?_⟩
  intro q
  simpa [Pi.single_apply, apply_ite] using hb q

/-- Projection to the first coordinates is injective on every row
space lying in a graph, including the space of simultaneous jets. -/
theorem curve_arbitrary_incidence (r a : ι → ℕ)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (U : ∀ j, Submodule K ((Fin (r j) ⊕ Fin (a j - r j)) → K))
    (hgraph : ∀ j z, z ∈ U j → ∀ q,
      algebraMap K L (z (.inr q)) = ∑ t, algebraMap K L (z (.inl t)) * x ⟨j, t, q⟩) :
    DominantCurveIncidence r a (fun j => finrank K (U j)) := by
  let proj (j : ι) : ((Fin (r j) ⊕ Fin (a j - r j)) → K) →ₗ[K] (Fin (r j) → K) :=
    { toFun := fun z t => z (.inl t)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he (j : ι) : finrank K ((U j).map (proj j)) = finrank K (U j) := by
    have inj : Function.Injective ((proj j).comp (U j).subtype) := by
      intro z y h
      have hl (t) : z.val (.inl t) = y.val (.inl t) := congrFun h t
      apply Subtype.ext
      funext t
      cases t with
      | inl t => exact hl t
      | inr q =>
        apply (algebraMap K L).injective
        rw [hgraph j _ z.property q, hgraph j _ y.property q]
        simp only [hl]
    have eq := LinearMap.finrank_range_of_inj inj
    rw [LinearMap.range_comp, Submodule.range_subtype] at eq
    exact eq
  have h := curve_projected_incidence r a x hx hk (fun j => (U j).map (proj j)) (by
    rintro j _ ⟨z, hz, rfl⟩
    exact ⟨fun q => z (.inr q), hgraph j z hz⟩)
  simpa only [he] using h

end Q484.Curve
