import Mathlib

/-! Period labels for the grid at lines 223–232 and their compatibility
at lines 1313–1317. We use coordinates in the specified period basis. -/

namespace Q484.Readout

variable {ι A B C V : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup V] [Module ℂ V]

noncomputable def periodFraction (N : ℕ) (a : ι → ℤ) : ι → ℂ :=
  fun i => (a i : ℂ) / (N : ℂ)

section
variable (E : (ι → ℂ) →+ C)
  (ker : ∀ z : ι → ℂ, E z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
  (N : ℕ) [NeZero N]

include ker in
theorem periodFraction_eq (a b : ι → ℤ) :
    E (periodFraction N a) = E (periodFraction N b) ↔
      (fun i => (a i : ZMod N)) = (fun i => (b i : ZMod N)) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [← sub_eq_zero, ← map_sub, ker, funext_iff]
  apply forall_congr'
  intro i
  change (∃ k : ℤ, (a i : ℂ) / N - (b i : ℂ) / N = k) ↔
    (a i : ZMod N) = (b i : ZMod N)
  simp only [← sub_div, ← Int.cast_sub]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h := (div_eq_iff hn).mp hk
    rw [mul_comm] at h
    exact_mod_cast h
  · rintro ⟨k, hk⟩
    refine ⟨k, (div_eq_iff hn).mpr ?_⟩
    rw [mul_comm]
    exact_mod_cast hk

noncomputable def periodValue (v : ι → ZMod N) : C :=
  E (periodFraction N (fun i => ((v i).val : ℤ)))

include ker in
theorem periodValue_cast (a : ι → ℤ) :
    periodValue E N (fun i => (a i : ZMod N)) = E (periodFraction N a) := by
  apply (periodFraction_eq E ker N _ _).mpr
  funext i
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

noncomputable def periodMap
    (hker : ∀ z : ι → ℂ, E z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    (ι → ZMod N) →+ C where
  toFun := periodValue E N
  map_zero' := by
    have h := periodValue_cast E hker N (fun _ => 0)
    have hz : periodFraction N (fun _ : ι => 0) = 0 := by
      funext i
      simp [periodFraction]
    rw [hz, map_zero] at h
    simp only [Int.cast_zero] at h
    exact h
  map_add' v w := by
    let a : ι → ℤ := fun i => ((v i).val : ℤ) + ((w i).val : ℤ)
    have h : v + w = (fun i => (a i : ZMod N)) := by
      funext i
      simp [a]
    rw [h, periodValue_cast E hker N a]
    unfold periodValue
    rw [← map_add]
    congr 1
    funext i
    simp [periodFraction, a, add_div]

include ker in
theorem periodMap_injective : Function.Injective (periodMap E N ker) := by
  intro v w h
  change E (periodFraction N (fun i => ((v i).val : ℤ))) =
    E (periodFraction N (fun i => ((w i).val : ℤ))) at h
  have he := (periodFraction_eq E ker N _ _).mp h
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he

include ker in
theorem periodMap_surjective (onto : Function.Surjective E) (t : C)
    (ht : N • t = 0) : ∃ v, periodMap E N ker v = t := by
  obtain ⟨z, rfl⟩ := onto t
  rw [← map_nsmul, ker] at ht
  choose a ha using ht
  refine ⟨(fun i => (a i : ZMod N)), ?_⟩
  change periodValue E N _ = E z
  rw [periodValue_cast E ker N a]
  congr 1
  funext i
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  apply (div_eq_iff hn).mpr
  rw [← ha i, Pi.smul_apply, nsmul_eq_mul, mul_comm]

include ker in
theorem periodMap_compatible (ℓ : ℕ) [NeZero ℓ] (hd : ℓ ∣ N) (a : ι → ℕ) :
    (N / ℓ) • periodMap E N ker (fun i => (a i : ZMod N)) =
      periodMap E ℓ ker (fun i => (a i : ZMod ℓ)) := by
  have h (m : ℕ) [NeZero m] :
      periodMap E m ker (fun i => (a i : ZMod m)) =
        E (periodFraction m (fun i => (a i : ℤ))) := by
    change periodValue E m (fun i => (a i : ZMod m)) = _
    simpa only [Int.cast_natCast] using periodValue_cast E ker m (fun i => (a i : ℤ))
  rw [h N, h ℓ, ← map_nsmul]
  congr 1
  funext i
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne ℓ)
  have he : ((N / ℓ : ℕ) : ℂ) * (ℓ : ℂ) = N := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [Pi.smul_apply, nsmul_eq_mul]
  unfold periodFraction
  rw [← mul_div_assoc, div_eq_div_iff hn hl, mul_right_comm, he, mul_comm]

end

private theorem period_descend {D : Type*} [AddCommGroup D]
    (j : A →+ B) (inj : Function.Injective j) (f : D →+ B)
    (hf : ∀ v, ∃ a, j a = f v) : ∃ g : D →+ A, ∀ v, j (g v) = f v := by
  choose g hg using hf
  refine ⟨{ toFun := g, map_zero' := ?_, map_add' := ?_ }, hg⟩
  · apply inj
    rw [hg, map_zero, map_zero]
  · intro x y
    apply inj
    change j (g (x + y)) = j (g x + g y)
    rw [hg, map_add, map_add, hg, hg]

private theorem period_torsion (m : ℕ) (f : (ι → ZMod m) →+ C) (v : ι → ZMod m) :
    m • f v = 0 := by
  rw [← map_nsmul]
  have hv : m • v = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [hv, map_zero]

/-- The maps into complex points are injective. Their images contain the
level torsion by algebraicity of torsion and the definition of the splitting
field. The analytic input is an exponential with its full period lattice. -/
theorem periodLabels_uniform (N : ℕ) [NeZero N]
    (j : A →+ B) (inj : Function.Injective j)
    (cover : ∀ b : B, N • b = 0 → ∃ a, j a = b)
    (k : B →+ C) (kinj : Function.Injective k)
    (algebraic : ∀ c : C, N • c = 0 → ∃ b, k b = c)
    (e : (ι → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : ι → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ (label : (ι → ZMod N) →+ A),
      (∀ v, k (j (label v)) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
      (∀ t : B, N • t = 0 → ∃ v, j (label v) = t) ∧
      Function.Injective label ∧
      ∀ (ℓ : ℕ) [NeZero ℓ], ℓ ∣ N → ∃ (smallLabel : (ι → ZMod ℓ) →+ B),
        Function.Injective smallLabel ∧
        ∀ a : ι → ℕ, (N / ℓ) • j (label (fun i => (a i : ZMod N))) =
          smallLabel (fun i => (a i : ZMod ℓ)) := by
  let E := exp.comp e.toLinearMap.toAddMonoidHom
  have he : Function.Surjective E := onto.comp e.surjective
  obtain ⟨large, hlarge⟩ := period_descend k kinj (periodMap E N ker)
    (fun v => algebraic _ (period_torsion N _ v))
  obtain ⟨label, hlabel⟩ := period_descend j inj large
    (fun v => cover _ (period_torsion N _ v))
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hlabel]
    exact hlarge v
  · intro t ht
    obtain ⟨v, hv⟩ := periodMap_surjective E ker N he (k t) (by
      rw [← map_nsmul, ht, map_zero])
    refine ⟨v, kinj ?_⟩
    rw [hlabel, hlarge, hv]
  · intro v w hv
    apply periodMap_injective E ker N
    rw [← hlarge, ← hlarge, ← hlabel, ← hlabel, hv]
  intro ℓ _ hd
  obtain ⟨small, hsmall⟩ := period_descend k kinj (periodMap E ℓ ker) (by
    intro v
    apply algebraic
    obtain ⟨m, hm⟩ := hd
    rw [hm, mul_nsmul, period_torsion, smul_zero])
  refine ⟨small, ?_, ?_⟩
  · intro v w hv
    apply periodMap_injective E ker ℓ
    rw [← hsmall, ← hsmall, hv]
  · intro a
    apply kinj
    rw [map_nsmul, hlabel, hlarge, hsmall]
    exact periodMap_compatible E ker N ℓ hd a

theorem periodLabels (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (hd : ℓ ∣ N)
    (j : A →+ B) (inj : Function.Injective j)
    (cover : ∀ b : B, N • b = 0 → ∃ a, j a = b)
    (k : B →+ C) (kinj : Function.Injective k)
    (algebraic : ∀ c : C, N • c = 0 → ∃ b, k b = c)
    (e : (ι → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : ι → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ B),
      (∀ t : B, N • t = 0 → ∃ v, j (label v) = t) ∧
      Function.Injective smallLabel ∧
      ∀ a : ι → ℕ, (N / ℓ) • j (label (fun i => (a i : ZMod N))) =
        smallLabel (fun i => (a i : ZMod ℓ)) := by
  obtain ⟨label, _, hs, _, H⟩ := periodLabels_uniform N j inj cover k kinj algebraic e exp onto ker
  obtain ⟨small, hi, hb⟩ := H ℓ hd
  exact ⟨label, small, hs, hi, hb⟩

end Q484.Readout
