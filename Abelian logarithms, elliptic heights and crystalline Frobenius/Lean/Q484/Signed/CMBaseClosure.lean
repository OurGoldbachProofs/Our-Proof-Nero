import Q484.Mixed.ClosurePadic
import Q484.Mixed.ClosureCompatible
import Q484.Mixed.ReceiveEquiv
import Q484.Signed.CMMarkEmbedding

namespace Q484.Signed
open Q484.Mixed Q484.Division NumberField IsDedekindDomain Q484.HeightGrid
noncomputable section

variable {Base K : Type} [Field Base] [NumberField Base] [NontriviallyNormedField K]
  [CharZero K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : Base →ₐ[ℚ] K)

def cmBaseClosure : IntermediateField ℚ_[p] K where
  toSubalgebra :=
    { (closureField σ).toSubalgebra.toSubsemiring with
      algebraMap_mem' := closureField_padic_mem p σ }
  inv_mem' := fun {_} h => (closureField σ).inv_mem h

theorem cmBaseClosure_carrier : (cmBaseClosure p σ : Set K) = closure (Set.range σ) := rfl

theorem cmBaseClosure_complete [CompleteSpace K] : CompleteSpace (cmBaseClosure p σ) := by
  have hc : IsClosed (cmBaseClosure p σ : Set K) := by
    rw [cmBaseClosure_carrier]
    exact isClosed_closure
  exact hc.isComplete.completeSpace_coe

def cmBasePoint (a : Base) : cmBaseClosure p σ :=
  ⟨σ a, show σ a ∈ closure (Set.range σ) from subset_closure ⟨a,rfl⟩⟩

variable [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F] [FiniteDimensional Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 1500000 in
theorem cm_base_receive_with_extension (hw : ∀ a ∈ place, ‖σ (a : Base)‖ < 1) :
    letI := σ.toRingHom.toAlgebra
    ∀ v : ↥(primesOverFinset place (𝓞 F)),
      ∃ (τ : F →ₐ[Base] K) (e : ↥(closureField τ) ≃+* receiveField F p place v)
        (j : ↥(cmBaseClosure p σ) →ₐ[ℚ] ↥(closureField τ)),
        Isometry e ∧ Isometry j ∧
        e.toRingHom.comp (closureFieldMap τ).toRingHom = algebraMap F (receiveField F p place v) ∧
        (∀ z, (j z : K) = z.val) ∧
        ∀ a, e (j (cmBasePoint p σ a)) =
          algebraMap F (receiveField F p place v) (algebraMap Base F a) := by
  letI := σ.toRingHom.toAlgebra
  intro v
  have hn : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : (vPrime (NeZero.ne place) v).asIdeal.LiesOver place :=
    placeAbove_liesOver (NeZero.ne place) v
  obtain ⟨τ,hτ⟩ := exists_compatible_embedding (L := K) place hw (vPrime (NeZero.ne place) v)
  obtain ⟨e,he,ha⟩ := receiveEquiv p place v τ hn hτ
  have sub : (cmBaseClosure p σ : Set K) ⊆ (closureField τ : Set K) := by
    rw [cmBaseClosure_carrier,closureField_carrier]
    apply closure_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨algebraMap Base F a,τ.commutes a⟩
  let j : ↥(cmBaseClosure p σ) →ₐ[ℚ] ↥(closureField τ) :=
    { toFun := fun x => ⟨x.val,sub x.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun a => by
        apply Subtype.ext
        change algebraMap ℚ K a = (closureField τ).val (algebraMap ℚ (closureField τ) a)
        simp }
  have base (a : F) : e.symm (closureFieldMap τ a) = algebraMap F (receiveField F p place v) a := by
    rw [← ha a,e.symm_apply_apply]
  refine ⟨τ,e.symm,j,Isometry.of_dist_eq ?_,fun _ _ => rfl,RingHom.ext base,
    fun _ => rfl,?_⟩
  · intro a b
    rw [← he.dist_eq (e.symm a) (e.symm b),e.apply_symm_apply,e.apply_symm_apply]
  · intro a
    rw [← base]
    apply congrArg e.symm
    exact Subtype.ext (τ.commutes a).symm

set_option maxHeartbeats 1500000 in
theorem cm_base_receive (hw : ∀ a ∈ place, ‖σ (a : Base)‖ < 1) :
    ∃ emb : ∀ v, ↥(cmBaseClosure p σ) →ₐ[ℚ] receiveField F p place v,
      (∀ v, Isometry (emb v)) ∧ ∀ v a, emb v (cmBasePoint p σ a) =
        algebraMap F (receiveField F p place v) (algebraMap Base F a) := by
  letI := σ.toRingHom.toAlgebra
  have one (v : ↥(primesOverFinset place (𝓞 F))) :
      ∃ f : ↥(cmBaseClosure p σ) →ₐ[ℚ] receiveField F p place v,
        Isometry f ∧ ∀ a, f (cmBasePoint p σ a) =
          algebraMap F (receiveField F p place v) (algebraMap Base F a) := by
    obtain ⟨τ,e,j,he,hj,_,_,h⟩ := cm_base_receive_with_extension p σ F place hw v
    let f : ↥(cmBaseClosure p σ) →ₐ[ℚ] receiveField F p place v :=
      { toRingHom := e.toRingHom.comp j.toRingHom
        commutes' := fun a => by simp }
    exact ⟨f,he.comp hj,h⟩
  choose emb h using one
  exact ⟨emb,fun v => (h v).1,fun v => (h v).2⟩

end
end Q484.Signed
