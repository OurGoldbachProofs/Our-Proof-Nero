import Q473Plus.Exact.FormalProducts
import Q473Plus.Exact.StandardLattice
import Q473Plus.Surface.Profile
import Q473Plus.Surface.ExpRadius

namespace Q473Plus.Exact
open Q473Plus.Surface NormedSpace Topology
variable {p : ℕ} [Fact p.Prime]

theorem surfaceDynkin
    (prod : formalWordIdentity (opBracket p)
      (fun x y => orderedConvolution (expCoeffs p x) (expCoeffs p y))
      (fun x y => monomialSeries p 1 (x+y) + monomialSeries p 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x))))
    (comm : formalWordIdentity (opBracket p)
      (fun x y => orderedConvolution (orderedConvolution
        (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
        (expCoeffs p (-y)))
      (fun x y => monomialSeries p 2 (x*y-y*x))) : SurfaceBCH p := by
  have hr := padic_exp_radius p (SurfaceEnd p)
  letI := surface_continuous_smul p
  letI := surface_torsion_free p
  obtain ⟨P,fg,op⟩ := standardLattice (p := p) (A := SurfaceEnd p)
  letI : NonarchimedeanAddGroup (SurfaceEnd p) := by
    refine { is_nonarchimedean := ?_ }
    intro U hU
    have cb : Continuous fun z : SurfaceEnd p × SurfaceEnd p => opBracket p z.1 z.2 := by
      change Continuous (fun z : SurfaceEnd p × SurfaceEnd p => z.1*z.2-z.2*z.1)
      fun_prop
    obtain ⟨M,_,hm,sub,_⟩ := deepLattice (opBracket p) cb P fg op U hU
    have om : IsOpen (M : Set (SurfaceEnd p)) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have ct : Filter.Tendsto (fun y => y - x) (𝓝 x) (𝓝 (0 : SurfaceEnd p)) := by
        have c : Continuous fun y : SurfaceEnd p => y - x := by fun_prop
        simpa only [sub_self] using c.tendsto x
      filter_upwards [ct.eventually hm] with y hy
      exact (M.sub_mem_iff_left hx).mp hy
    exact ⟨⟨M.toAddSubgroup,om⟩,sub⟩
  obtain ⟨I,J,M,h⟩ := dynkinChart hr (opBracket p) (fun _ _ => rfl)
    opBracket_jacobi P fg op (formalProducts hr (opBracket p) prod comm)
  exact ⟨I,J,hr,M,h⟩

end Q473Plus.Exact
