import Q484.Geometry.Detector
import Q484.JointCrystal.CurveBertrand

namespace Q484.JointCrystal
open Q484.Geometry
variable {I E : Type} [Fintype I] [DecidableEq I] [AddCommGroup E]

theorem curve_row_of_inclusions (f : (I → E) →+ E)
    (hc : ∀ i : I, ∃ n : ℤ, ∀ x : E, f (Pi.single i x) = n • x) :
    ∃ n : I → ℤ, ∀ x : I → E, f x = ∑ i, n i • x i := by
  choose n hn using hc
  refine ⟨n,fun x => ?_⟩
  have h : (∑ i, Pi.single i (x i)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ i, Pi.single i (x i)) := congrArg f h.symm
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hn i _

theorem curve_multiple_full (x : I → E) (H : AddSubgroup (I → E))
    (indep : ∀ n : I → ℤ, (∑ i, n i • x i) = 0 → n = 0)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • x ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : E => n • z))
    (maps : AddSubgroup ((I → E) →+ E))
    (proj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : E, f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → E)) (n : ℕ)
      (u : (I → E) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → E) + (b : I → E)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps) : H = ⊤ := by
  by_contra hp
  obtain ⟨D,n,u,hn,hu,hm⟩ := complement hp
  have split := quasiProjection_of_complement H D maps
    (Set.range (fun i : I => (detectorProjection i).comp H.subtype))
    (fun i => ⟨i,rfl⟩) n hn u hu (by rintro _ ⟨i,rfl⟩; exact hm i)
  obtain ⟨f,hf,hne,hkill⟩ := detector_of_quasiProjection H maps proj div (fun _ => split) hp
  obtain ⟨c,hc⟩ := curve_row_of_inclusions f (nonCM f hf)
  obtain ⟨m,hpos,hx⟩ := multiple
  have h := hkill _ hx
  rw [map_nsmul,hc,Finset.smul_sum] at h
  have hz : (fun i => (m : ℤ) * c i) = 0 := by
    apply indep
    simpa only [mul_smul,Nat.cast_smul_eq_nsmul ℤ] using h
  have he : c = 0 := by
    funext i
    exact (mul_eq_zero.mp (show (m : ℤ) * c i = 0 from congrFun hz i)).resolve_left
      (Int.natCast_ne_zero.mpr hpos.ne')
  apply hne
  ext y
  simp [hc,he]

end Q484.JointCrystal

