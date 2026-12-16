import Q473Plus.Lie.Quadrics
namespace Q473Plus.Lie.Greenberg
open Polynomial

theorem form_chart {A R K E ι τ : Type*} [CommRing A] [CommRing R] [IsDomain R]
    [Field K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Fintype ι] (h : A →+* R) (onto : Function.Surjective h)
    (a : τ → Option ι → Option ι → A) (y : ι → E)
    (hy : ∀ t, form (a t) ((algebraMap K E).comp ((algebraMap R K).comp h)) 1 y = 0) :
    ∃ M : A[X], M.Monic ∧ 0 < M.natDegree ∧ ∃ q : A, h q ≠ 0 ∧
      ∃ w : ι → A[X], ∀ t, M.map h ∣ (form (a t) C (C q) w).map h := by
  obtain ⟨z,N,hm,hd,hz,r,hr,v,hv⟩ := power_chart R K y
  obtain ⟨M,hM,hdeg,mon⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective onto N) hm
  obtain ⟨q,hq⟩ := onto r
  choose w hw using fun i => Polynomial.map_surjective h onto (v i)
  refine ⟨M,mon,hdeg.symm ▸ hd,q,by rwa [hq],w,fun t => ?_⟩
  rw [hM,form_commute,hq]
  simp only [hw]
  apply hz
  let j := (aeval z : K[X] →ₐ[K] E).toRingHom.comp (mapRingHom (algebraMap R K))
  have he : j.comp (C.comp h) = (algebraMap K E).comp ((algebraMap R K).comp h) := by
    ext x
    simp [j]
  have hr' : j (C r) = algebraMap K E (algebraMap R K r) := by simp [j]
  have hv' (i : ι) : j (v i) = algebraMap K E (algebraMap R K r) * y i := hv i
  change j (form (a t) (C.comp h) (C r) v) = 0
  rw [form_map,he,hr']
  simp only [hv']
  simpa only [mul_one,hy,mul_zero] using
    form_scale (a t) ((algebraMap K E).comp ((algebraMap R K).comp h)) 1 y
      (algebraMap K E (algebraMap R K r))

end Q473Plus.Lie.Greenberg

