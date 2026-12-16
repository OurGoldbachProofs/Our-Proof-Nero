import Q484.Curve.GlobalEmbeddings
import Q484.Curve.LocalTrace

namespace Q484.Curve
open Polynomial Module
noncomputable section
open scoped Classical

variable [DecidableEq DescentField]

variable {F : Type} [Field F] [CharZero F] [Algebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] [IsGalois ℚ_[2] F]
    [DecidableEq F] [DecidableEq ℚ_[2]]

theorem globalPointTrace_res (ι : DescentField →+* F) (P : (descentCurve ℚ).Point) :
    descentPointMap ι (descentPointMap (algebraMap ℚ DescentField) P) =
      descentPointMap (algebraMap ℚ_[2] F) (descentPointMap (algebraMap ℚ ℚ_[2]) P) := by
  rw [descentPointMap_comp, descentPointMap_comp, Subsingleton.elim
    (ι.comp (algebraMap ℚ DescentField)) ((algebraMap ℚ_[2] F).comp (algebraMap ℚ ℚ_[2]))]

theorem globalPointTrace_comm (ι : DescentField →+* F) (hd : finrank ℚ_[2] F = 5)
    (P : (descentCurve DescentField).Point) :
    localPointTrace hd (descentPointMap ι P) =
      descentPointMap (algebraMap ℚ ℚ_[2]) (globalPointTrace P) := by
  have root : (ι descentTheta)^5 = (ι descentTheta)^3 + 1 := by
    simpa using congrArg ι descentThetaRelation
  obtain ⟨σ,ho,hi,hr⟩ := localTwoFiveRoots hd root
  let r (i : Fin 5) := (σ ^ i.val) (ι descentTheta)
  have hs : ((descentQuintic ℚ).map (algebraMap ℚ F)).Splits := by
    rw [show (descentQuintic ℚ).map (algebraMap ℚ F) = descentQuintic F by
      simp [descentQuintic]]
    apply splits_iff_card_roots.mpr
    apply le_antisymm (card_roots' _)
    have h : Finset.univ.image r ⊆ (descentQuintic F).roots.toFinset := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (descentQuinticMonic F).ne_zero).mpr
      simp only [IsRoot, descentQuintic, eval_sub, eval_pow, eval_X, eval_one, r, hr]
      ring
    have hc := (Finset.card_le_card h).trans (Multiset.toFinset_card_le _)
    simpa [Finset.card_image_of_injective Finset.univ (show Function.Injective r from hi), descentQuinticDegree] using hc
  let ext : TraceSplittingField →ₐ[ℚ] F := IsSplittingField.lift _ _ hs
  let e := traceEnumeration F hs
  let emb (i : Fin 5) : DescentField →ₐ[ℚ] F :=
    { toRingHom := (localTraceEmbeddings hd i).comp ι
      commutes' := fun a => DFunLike.congr_fun (Subsingleton.elim
        (((localTraceEmbeddings hd i).comp ι).comp (algebraMap ℚ DescentField))
        (algebraMap ℚ F)) a }
  have hinj : Function.Injective emb := by
    intro i j h
    obtain ⟨s,hs'⟩ := (localPowersBijective hd ho).surjective (localTraceEnumeration hd i)
    obtain ⟨t,ht'⟩ := (localPowersBijective hd ho).surjective (localTraceEnumeration hd j)
    have hv : localTraceEnumeration hd i (ι descentTheta) =
        localTraceEnumeration hd j (ι descentTheta) := DFunLike.congr_fun h descentTheta
    rw [← hs', ← ht'] at hv
    have hst := hi hv
    subst t
    exact (localTraceEnumeration hd).injective (hs'.symm.trans ht')
  let perm := Equiv.ofBijective (e.symm ∘ emb)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.symm.injective.comp hinj, rfl⟩)
  let g (i : Fin 5) := ext.comp (globalTraceEnumeration i)
  have hg : Function.Injective g := by
    intro i j h
    apply globalTraceEnumeration.injective
    apply AlgHom.ext
    intro z
    exact ext.injective (DFunLike.congr_fun h z)
  let perm' := Equiv.ofBijective (e.symm ∘ g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.symm.injective.comp hg, rfl⟩)
  refine pointTrace_comm ℚ _ _ _ _ ι (algebraMap ℚ ℚ_[2]) ext.toRingHom
    (Subsingleton.elim _ _) (perm'.trans perm.symm) ?_ P
  intro i
  have he : g i = emb ((perm'.trans perm.symm) i) := by
    apply e.symm.injective
    exact (perm.apply_symm_apply (perm' i)).symm
  exact congrArg AlgHom.toRingHom he

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

/-- Mordell–Weil supplies the global finite generation. On the local
side use topological compactness and the two open logarithm charts. -/
theorem arithmetic_global_trace_rank
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (ι : DescentField →+* F) (hd : finrank ℚ_[2] F = 5)
    {O R k : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O F] [IsFractionRing O F] [CommRing R] [Field k] [Fintype k]
    (q : O →+* R) (ρ : R →+* k) (card : Fintype.card k = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (e : ι descentTheta = algebraMap O F t)
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V) :
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 := by
  exact arithmetic_local_trace_rank ι hd q ρ card surj four two nz t ht e
    globalPointTrace (descentPointMap (algebraMap ℚ DescentField)) globalPointTrace_degree
    (descentPointMap (algebraMap ℚ ℚ_[2])) (globalPointTrace_comm ι hd)
    (globalPointTrace_res ι) U hU u V hV v

end
end Q484.Curve




