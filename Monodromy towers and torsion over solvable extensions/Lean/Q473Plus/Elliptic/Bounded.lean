import Q473Plus.Elliptic.Frame
import Q473Plus.Elliptic.Deep

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Filter Topology
variable {p : ℕ} [Fact p.Prime]

def includeTriple : Triple ℤ_[p] →ₗ[ℤ_[p]] Triple ℚ_[p] where
  toFun x := (x.1,x.2.1,x.2.2)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp [Algebra.smul_def]

theorem integral_fg (X : Set (Triple ℚ_[p]))
    (bound : ∀ x ∈ X, ‖x.1‖ ≤ 1 ∧ ‖x.2.1‖ ≤ 1 ∧ ‖x.2.2‖ ≤ 1) :
    (Submodule.span ℤ_[p] X).FG := by
  have h : Submodule.span ℤ_[p] X ≤ includeTriple.range := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a,b,c⟩ := bound x hx
    exact ⟨(⟨x.1,a⟩,⟨x.2.1,b⟩,⟨x.2.2,c⟩),rfl⟩
  have hf : ((Submodule.span ℤ_[p] X).comap includeTriple).FG :=
    IsNoetherian.noetherian _
  have hm := hf.map includeTriple
  rwa [Submodule.map_comap_eq_of_le h] at hm

theorem bracket_fg (L : Submodule ℤ_[p] (Triple ℚ_[p])) (fg : L.FG) :
    (bracketSpan (bracket ℤ_[p]) L).FG := by
  have h := Submodule.FG.map₂ (bracket ℤ_[p]) fg fg
  rw [Submodule.map₂_eq_span_image2] at h
  exact h

theorem compact_fg {G : Type*} [TopologicalSpace G] [CompactSpace G]
    (f : G → Triple ℚ_[p]) (hf : Continuous f) (X : Set (Triple ℚ_[p]))
    (sub : X ⊆ Set.range f) : (Submodule.span ℤ_[p] X).FG := by
  obtain ⟨C,hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul (tendsto_const_nhds (x := C))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  let c := (p : ℚ_[p])^n
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  have hf' : (Submodule.span ℤ_[p] ((scale ℤ_[p] c) '' X)).FG := by
    apply integral_fg
    rintro _ ⟨x,hx,rfl⟩
    have h : ‖scale ℤ_[p] c x‖ ≤ 1 := by
      change ‖c • x‖ ≤ 1
      rw [norm_smul]
      apply (mul_le_mul_of_nonneg_left (hC _ (sub hx)) (norm_nonneg c)).trans
      simpa only [c,norm_pow] using hn.le
    simpa only [Prod.norm_def,max_le_iff] using h
  have h := hf'.map (scale ℤ_[p] c⁻¹)
  rw [Submodule.map_span,Set.image_image] at h
  have eq : (fun x : Triple ℚ_[p] => scale ℤ_[p] c⁻¹ (scale ℤ_[p] c x)) = id :=
    funext fun x => inv_smul_smul₀ hc x
  rw [eq,Set.image_id] at h
  exact h

end Q473Plus.Elliptic
