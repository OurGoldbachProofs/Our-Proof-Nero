import Q473Plus.Exact.DeepLattice
import Q473Plus.Exact.DynkinCoefficients
import Q473Plus.Exact.MatrixRemainder
import Q473Plus.Exact.LocalProducts

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie Q473Plus.Cad NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

def dynkinExpansion (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (F : FormalMultilinearSeries ℚ_[p] (A × A) A) : Prop :=
  ∃ (count : ℕ → ℕ) (word : ∀ n, Fin (count n) → DynkinTerm n),
    ∀ x y n, F n (fun _ => (x,y)) = ∑ i, (word n i).value B x y

def formalDynkin (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) : Prop :=
  ∀ F G : FormalMultilinearSeries ℚ_[p] (A × A) A,
    (∀ᶠ z in 𝓝 (0 : A × A),
      HasSum (fun n => F n fun _ => z) (matrixLog hr (exp z.1 * exp z.2) -
        (z.1 + z.2 + (2 : ℚ_[p])⁻¹ • (z.1*z.2-z.2*z.1))) ∧
      HasSum (fun n => G n fun _ => z)
        (matrixLog hr (exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2)) - (z.1*z.2-z.2*z.1))) →
    dynkinExpansion B F ∧ dynkinExpansion B G

theorem dynkinChart (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (br : ∀ x y, B x y = x*y-y*x)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG) (op : (P : Set A) ∈ 𝓝 0)
    (formula : formalDynkin hr B) :
    ∃ (I J : Type) (M : Submodule ℤ_[p] A), (M : Set A) ∈ 𝓝 0 ∧
      (∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) ∧
      (∀ x ∈ M, matrixLog hr (exp x) = x) ∧
      (∀ x ∈ M, ∀ y ∈ M, ∃ (w t : A) (f : I → A),
        exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
        HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) ∧
      (∀ x ∈ M, ∀ y ∈ M, ∃ (w : A) (f : J → A),
        exp x * exp y * exp (-x) * exp (-y) = exp (B x y + w) ∧
        HasSum f w ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i)) := by
  obtain ⟨F,G,h⟩ := matrixRemainder hr
  obtain ⟨⟨m,u,hu⟩,⟨n,v,hv⟩⟩ := formula F G h
  obtain ⟨U,hU,right⟩ := localProducts hr
  obtain ⟨T,hT,series⟩ := pairNeighborhood
    (fun x y => HasSum (fun k => F k fun _ => (x,y)) (matrixLog hr (exp x * exp y) -
      (x + y + (2 : ℚ_[p])⁻¹ • (x*y-y*x))) ∧
      HasSum (fun k => G k fun _ => (x,y))
        (matrixLog hr (exp x * exp y * exp (-x) * exp (-y)) - (x*y-y*x))) h
  have cb : Continuous fun z : A × A => B z.1 z.2 := by
    simp only [br]
    fun_prop
  obtain ⟨M,hfg,hop,sub,power⟩ := deepLattice B cb P fg op _
    (inter_mem (inter_mem hU hT) (inter_mem (Metric.eball_mem_nhds 0 hr) (matrixLog_exp hr)))
  refine ⟨Σ k, Fin (m k),Σ k, Fin (n k),M,hop,fun x hx => (sub hx).2.1,
    fun x hx => (sub hx).2.2,?_,?_⟩
  · intro x hx y hy
    let t := (2 : ℚ_[p])⁻¹ • (x*y-y*x)
    obtain ⟨w,f,he,hs,hw⟩ := dynkinCoefficients B jac M hfg power x y hx hy hr
      (exp x * exp y) (x+y+t) (right x (sub hx).1.1 y (sub hy).1.1).1
      (fun k => F k fun _ => (x,y)) (series x (sub hx).1.2 y (sub hy).1.2).1 m u (hu x y)
    refine ⟨t+w,t,f,by rwa [← add_assoc],?_,by rwa [add_sub_cancel_left],hw⟩
    rw [br,← IsScalarTower.algebraMap_smul ℚ_[p] (2 : ℤ_[p]) t,map_ofNat]
    exact smul_inv_smul₀ (by norm_num : (2 : ℚ_[p]) ≠ 0) _
  · intro x hx y hy
    simp only [br x y]
    exact dynkinCoefficients B jac M hfg power x y hx hy hr
      _ (x*y-y*x) (right x (sub hx).1.1 y (sub hy).1.1).2
      (fun k => G k fun _ => (x,y)) (series x (sub hx).1.2 y (sub hy).1.2).2 n v (hv x y)

end Q473Plus.Exact
