import Q473Plus.Exact.ConjugateLog
import Mathlib.Algebra.Lie.Semisimple.Basic

namespace Q473Plus.Exact
open NormedSpace

theorem full_of_hits_atoms {K V : Type*} [Field K] [LieRing V] [LieAlgebra K V]
    [LieAlgebra.IsSemisimple K V] (D : Submodule K V)
    (stable : ∀ x y : V, y ∈ D → ⁅x,y⁆ ∈ D)
    (hit : ∀ I : LieIdeal K V, IsAtom I → ∃ x ∈ D, x ∉ Iᶜ) : D = ⊤ := by
  let J : LieIdeal K V := { D with lie_mem := fun {x y} hy => stable x y hy }
  have top : J = ⊤ := by
    apply top_unique
    rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := V)]
    refine sSup_le fun I hI => ?_
    change IsAtom I at hI
    apply hI.not_disjoint_iff_le.mp
    intro hd
    obtain ⟨x,hx,hn⟩ := hit I hI
    exact hn ((le_compl_iff_disjoint_right.mpr hd.symm : J ≤ Iᶜ) hx)
  apply top_unique
  intro x _
  change x ∈ J
  rw [top]
  trivial

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    {V : Type*} [LieRing V] [LieAlgebra ℚ_[p] V] [LieAlgebra.IsSemisimple ℚ_[p] V]
    {G : Type*} [Group G] {I : Type*}

theorem conjugate_orbit_full (ι : V →ₗ[ℚ_[p]] A) (inj : Function.Injective ι)
    (br : ∀ x y, ι ⁅x,y⁆ = ι x * ι y - ι y * ι x)
    (ρ : G →* Aˣ) (X : G → V)
    (small : ∀ g, ι (X g) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g, exp (ι (X g)) = (ρ g).val)
    (sp : Submodule.span ℚ_[p] (Set.range X) = ⊤)
    (act : G → V → V)
    (ad : ∀ g x, ι (act g x) = (ρ g).val * ι x * (ρ g⁻¹).val)
    (y : I → V) (hit : ∀ J : LieIdeal ℚ_[p] V, IsAtom J → ∃ i, y i ∉ Jᶜ) :
    Submodule.span ℚ_[p] (Set.range fun t : G × I => act t.1 (y t.2)) = ⊤ := by
  let D := Submodule.span ℚ_[p] (Set.range fun t : G × I => act t.1 (y t.2))
  let T := D.map ι
  have stable (g : G) (v : V) (hv : v ∈ D) :
      (ρ g).val * ι v * (ρ g⁻¹).val ∈ T := by
    unfold D at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨a,i⟩,rfl⟩ := hv
      refine ⟨act (g*a) (y i),Submodule.subset_span ⟨(g*a,i),rfl⟩,?_⟩
      simp only [ad,map_mul,mul_inv_rev,Units.val_mul,mul_assoc]
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add,mul_add,add_mul]
      exact T.add_mem hu hv
    | smul c u _ hu =>
      rw [map_smul,mul_smul_comm,smul_mul_assoc]
      exact T.smul_mem c hu
  apply full_of_hits_atoms D
  · intro x v hv
    have hx : x ∈ Submodule.span ℚ_[p] (Set.range X) := by rw [sp]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      have neg : exp (-ι (X g)) = (ρ g⁻¹).val := by
        have hn : -ι (X g) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
          simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using small g
        have hi : (ρ g).val * exp (-ι (X g)) = 1 := by
          rw [← lift,← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right
            (small g) hn,add_neg_cancel,exp_zero]
        rw [map_inv]
        calc
          _ = ((ρ g)⁻¹).val * ((ρ g).val * exp (-ι (X g))) := by
            rw [← mul_assoc,Units.inv_mul,one_mul]
          _ = _ := by rw [hi,mul_one]
      have h : ι ⁅X g,v⁆ ∈ T := by
        rw [br]
        refine log_bracket_mem T (small g) ⟨v,hv,rfl⟩ fun n => ?_
        simpa only [lift,neg,← inv_pow,map_pow,Units.val_pow_eq_pow_val] using stable (g^n) v hv
      obtain ⟨w,hw,he⟩ := h
      exact inj he ▸ hw
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact D.add_mem ha hb
    | smul c a _ ha => rw [smul_lie]; exact D.smul_mem c ha
  · intro J hJ
    obtain ⟨i,hi⟩ := hit J hJ
    refine ⟨y i,Submodule.subset_span ⟨(1,i),?_⟩,hi⟩
    apply inj
    simp [ad]

end Q473Plus.Exact
