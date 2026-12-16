import Q484.Curve.KummerNatural

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero K] [CharZero F]
    [DecidableEq K] [DecidableEq F]

theorem descentPointMap_injective (ι : K →+* F) :
    Function.Injective (descentPointMap ι) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · contradiction
  · contradiction
  · rw [descentPointMap_some, descentPointMap_some, Point.some.injEq] at he
    rw [Point.some.injEq]
    exact ⟨ι.injective he.1, ι.injective he.2⟩

variable (B : Type*) [Field B] [CharZero B] [DecidableEq B] [Algebra B F]
    [IsGalois B F] [FiniteDimensional B F]

theorem descentPoint_fixed (P : (descentCurve F).Point)
    (fixed : ∀ σ : F ≃ₐ[B] F, descentPointMap σ.toRingEquiv.toRingHom P = P) :
    ∃ Q, descentPointMap (algebraMap B F) Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have xy (σ : F ≃ₐ[B] F) : σ x = x ∧ σ y = y := by
      have he := fixed σ
      rw [descentPointMap_some, Point.some.injEq] at he
      exact he
    have hx : x ∈ Set.range (algebraMap B F) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      exact fun σ => (xy σ).1
    have hy : y ∈ Set.range (algebraMap B F) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      exact fun σ => (xy σ).2
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    have eq : v^2 = u^3-u := by
      apply (algebraMap B F).injective
      simpa using (descentCurveEquation _ _).mp h.1
    exact ⟨.some u v (equation_iff_nonsingular.mp ((descentCurveEquation _ _).mpr eq)),rfl⟩

omit [DecidableEq K] [DecidableEq F] [DecidableEq B] [CharZero K] [CharZero F]
  [CharZero B] [IsGalois B F] [FiniteDimensional B F] in
theorem pointTrace_stable [Algebra B K] (e : Fin 5 ≃ (K →ₐ[B] F))
    (σ : F ≃ₐ[B] F) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i,
      σ.toRingEquiv.toRingHom.comp (e i).toRingHom = (e (π i)).toRingHom := by
  let post : Equiv.Perm (K →ₐ[B] F) :=
    { toFun := fun a => σ.toAlgHom.comp a
      invFun := fun a => σ.symm.toAlgHom.comp a
      left_inv := by intro a; ext x; exact σ.symm_apply_apply (a x)
      right_inv := by intro a; ext x; exact σ.apply_symm_apply (a x) }
  refine ⟨(e.trans post).trans e.symm, fun i => ?_⟩
  change _ = (e (e.symm (post (e i)))).toRingHom
  rw [e.apply_symm_apply]
  rfl

variable (ι : Fin 5 → K →+* F)
    (stable : ∀ σ : F ≃ₐ[B] F, ∃ π : Equiv.Perm (Fin 5),
      ∀ i, σ.toRingEquiv.toRingHom.comp (ι i) = ι (π i))

include stable in
theorem pointTrace_exists (P : (descentCurve K).Point) :
    ∃ Q, descentPointMap (algebraMap B F) Q = ∑ i, descentPointMap (ι i) P := by
  apply descentPoint_fixed
  intro σ
  obtain ⟨π,hπ⟩ := stable σ
  rw [map_sum]
  simp only [descentPointMap_comp, hπ]
  exact Equiv.sum_comp π (fun i => descentPointMap (ι i) P)

include stable in
def pointTrace : (descentCurve K).Point →+ (descentCurve B).Point where
  toFun P := (pointTrace_exists B ι stable P).choose
  map_zero' := by
    apply descentPointMap_injective (algebraMap B F)
    rw [(pointTrace_exists B ι stable 0).choose_spec]
    simp
  map_add' P Q := by
    apply descentPointMap_injective (algebraMap B F)
    rw [map_add, (pointTrace_exists B ι stable (P+Q)).choose_spec,
      (pointTrace_exists B ι stable P).choose_spec, (pointTrace_exists B ι stable Q).choose_spec]
    simp only [map_add, Finset.sum_add_distrib]

theorem pointTrace_sum (P : (descentCurve K).Point) :
    descentPointMap (algebraMap B F) (pointTrace B ι stable P) =
      ∑ i, descentPointMap (ι i) P :=
  (pointTrace_exists B ι stable P).choose_spec

theorem pointTrace_degree (incl : B →+* K) (hincl : ∀ i, (ι i).comp incl = algebraMap B F)
    (P : (descentCurve B).Point) :
    pointTrace B ι stable (descentPointMap incl P) = 5 • P := by
  apply descentPointMap_injective (algebraMap B F)
  rw [pointTrace_sum, map_nsmul]
  simp [descentPointMap_comp, hincl]

theorem pointTrace_invariant (τ : K →+* K) (π : Equiv.Perm (Fin 5))
    (hτ : ∀ i, (ι i).comp τ = ι (π i)) (P : (descentCurve K).Point) :
    pointTrace B ι stable (descentPointMap τ P) = pointTrace B ι stable P := by
  apply descentPointMap_injective (algebraMap B F)
  rw [pointTrace_sum, pointTrace_sum]
  simp only [descentPointMap_comp, hτ]
  exact Equiv.sum_comp π (fun i => descentPointMap (ι i) P)

theorem pointTrace_comm {C L M : Type*} [Field C] [Field L] [Field M]
    [CharZero C] [CharZero L] [CharZero M] [DecidableEq C] [DecidableEq L] [DecidableEq M]
    [Algebra C M] [IsGalois C M] [FiniteDimensional C M]
    (κ : Fin 5 → L →+* M)
    (stable' : ∀ σ : M ≃ₐ[C] M, ∃ π : Equiv.Perm (Fin 5),
      ∀ i, σ.toRingEquiv.toRingHom.comp (κ i) = κ (π i))
    (loc : K →+* L) (base : B →+* C) (ext : F →+* M)
    (hb : ext.comp (algebraMap B F) = (algebraMap C M).comp base)
    (π : Equiv.Perm (Fin 5)) (he : ∀ i, ext.comp (ι i) = (κ (π i)).comp loc)
    (P : (descentCurve K).Point) :
    pointTrace C κ stable' (descentPointMap loc P) =
      descentPointMap base (pointTrace B ι stable P) := by
  apply descentPointMap_injective (algebraMap C M)
  rw [pointTrace_sum, descentPointMap_comp, ← hb, ← descentPointMap_comp,
    pointTrace_sum, map_sum]
  simp only [descentPointMap_comp, he]
  exact (Equiv.sum_comp π (fun i => descentPointMap ((κ i).comp loc) P)).symm

end
end Q484.Curve
