import Q484.Stopping.SectionRank
import Q484.Stopping.SectionBasis
import Q484.Stopping.SectionHeight
import Q484.Main.SelectedSequence

namespace Q484.Stopping
open Q484.Main Q484.Scales Q484.Readout Filter Module

theorem selected_section_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ) {b d : ℕ}
    (hb : 0 < b) (hd : d = Fintype.card (Fin k → Letter ι))
    (φ : (TensorWord ι k → ℚ) →ₗ[ℚ] ℚ) :
    ∀ᶠ r in atTop, ∀ j : ℕ,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r j
      let V := equationSpace ℚ F ⊓ LinearMap.ker φ
      ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (rationalLattice V),
        (∀ i y, |(B i : TensorWord ι k → ℤ) y| ≤ (2:ℤ)^Scales.count b r j) ∧
        V = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : TensorWord ι k → ℤ) y : ℚ)) := by
  obtain ⟨g,T,hg,he⟩ := section_equations φ
  filter_upwards [eventually_ge_atTop (d.factorial*d+d+T*d+1)] with r hr
  intro j F V
  have hF (f) (hf : f ∈ F) (y) : (f y).natAbs ≤ 2^prevBits b r j := by
    rcases hf with hs | ⟨l,hl,hf,_⟩
    · exact (symmetric_form_bound hs y).trans (show 0 < 2^prevBits b r j by positivity)
    · have hh : ((f y).natAbs : ℤ) ≤ ((2^prevBits b r j:ℕ):ℤ) := by
        rw [Int.natCast_natAbs]
        exact (hf y).trans (previous_cutoff hb (by omega) hl)
      exact_mod_cast hh
  obtain ⟨u,m,hum,B,hB,hspan⟩ := sectionBasis F g _ T hF hg
  have hi : rationalLattice V = integralSolutions (insert g F) := (he F).2.symm
  rw [hi]
  refine ⟨m,B,?_,(he F).1.symm.trans hspan⟩
  intro i y
  apply (hB i y).trans
  exact_mod_cast section_height_bound (j := j) hb hr (hum.trans hd.symm)

end Q484.Stopping
