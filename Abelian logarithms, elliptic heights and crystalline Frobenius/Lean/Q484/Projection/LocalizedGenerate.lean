import Q484.Projection.LocalizedClear

namespace Q484.Projection
open MvPolynomial Q484.Arch
noncomputable section
set_option maxHeartbeats 700000

variable {ι σ F B : Type*} [Field F] [CommRing B] [Algebra F B]
    [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]

def localizedGenerators (σ F : Type*) [Field F] {B : Type*} [CommRing B]
    [Algebra F B] [Algebra (MvPolynomial σ F) B] (basis : ι → B) (d : B) :
    MvPolynomial (σ ⊕ ι ⊕ Unit) F →ₐ[F] Localization.Away d :=
  aeval (Sum.elim (fun i => algebraMap B (Localization.Away d)
    (algebraMap (MvPolynomial σ F) B (X i)))
    (Sum.elim (fun i => algebraMap B (Localization.Away d) (basis i))
      (fun _ => IsLocalization.Away.invSelf d)))

theorem localizedGenerators_surj_of_span (basis : ι → B) (d : B) [Fintype ι]
    (h : ∀ s : B, ∃ n : ι → MvPolynomial σ F,
      (∑ i, algebraMap (MvPolynomial σ F) B (n i) * basis i) = d * s) :
    Function.Surjective (localizedGenerators σ F basis d) := by
  let D := Localization.Away d
  let φ := localizedGenerators σ F basis d
  let r := algebraMap B D
  let u : D := IsLocalization.Away.invSelf d
  have hu : r d * u = 1 := IsLocalization.Away.mul_invSelf d
  have ux : u ∈ φ.range := by
    refine ⟨X (.inr (.inr ())), ?_⟩
    exact aeval_X _ _
  have bx (i : ι) : r (basis i) ∈ φ.range := by
    refine ⟨X (.inr (.inl i)), ?_⟩
    exact aeval_X _ _
  have px (p : MvPolynomial σ F) : r (algebraMap (MvPolynomial σ F) B p) ∈ φ.range := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change algebraMap B D (algebraMap (MvPolynomial σ F) B
        (algebraMap F (MvPolynomial σ F) a)) ∈ φ.range
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact φ.range.algebraMap_mem a
    | add p q hp hq =>
      rw [map_add (algebraMap (MvPolynomial σ F) B), map_add r]
      exact φ.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul (algebraMap (MvPolynomial σ F) B), map_mul r]
      refine φ.range.mul_mem hp ⟨X (.inl i), ?_⟩
      exact aeval_X _ _
  intro z
  obtain ⟨n,s,hs⟩ := IsLocalization.Away.surj d z
  obtain ⟨a,ha⟩ := h s
  have hds : r (d * s) ∈ φ.range := by
    rw [← ha, map_sum r]
    apply φ.range.sum_mem
    intro i _
    rw [map_mul r]
    exact φ.range.mul_mem (px _) (bx i)
  have hsz : r s ∈ φ.range := by
    have he : r (d * s) * u = r s := by rw [map_mul, mul_right_comm, hu, one_mul]
    exact he ▸ φ.range.mul_mem hds ux
  have he : r s * u ^ n = z := by
    change z * r d ^ n = r s at hs
    rw [← hs, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  change z ∈ φ.range
  exact he ▸ φ.range.mul_mem hsz (φ.range.pow_mem ux n)

variable {K L : Type*} [Fintype ι] [DecidableEq ι] [IsDomain B]
    [Module.Finite (MvPolynomial σ F) B] [IsIntegrallyClosed (MvPolynomial σ F)]
    [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [IsFractionRing B L]
    [Algebra (MvPolynomial σ F) L] [IsScalarTower (MvPolynomial σ F) B L]
    [IsScalarTower (MvPolynomial σ F) K L]

theorem localizedGenerators_surjective (b : Module.Basis ι K L) (basis : ι → B)
    (hb : ∀ i, algebraMap B L (basis i) = b i)
    (A : Matrix ι ι (MvPolynomial σ F))
    (hA : (algebraMap (MvPolynomial σ F) K).mapMatrix A = Algebra.traceMatrix K b) :
    Function.Surjective (localizedGenerators σ F basis (algebraMap (MvPolynomial σ F) B A.det)) := by
  classical
  apply localizedGenerators_surj_of_span
  intro s
  have hi (t : B) : IsIntegral (MvPolynomial σ F) (algebraMap B L t) :=
    (Algebra.IsIntegral.isIntegral (R := MvPolynomial σ F) t).map
      (IsScalarTower.toAlgHom (MvPolynomial σ F) B L)
  obtain ⟨_, v, _, hv, _, _⟩ := traceBasis_regular b (algebraMap B L s)
    (MvPolynomial σ F) (fun i => hb i ▸ hi (basis i)) (hi s)
  exact ⟨fun i => ∑ j, A.adjugate i j * v j, trace_clear b basis hb s A v hA hv⟩

end
end Q484.Projection
