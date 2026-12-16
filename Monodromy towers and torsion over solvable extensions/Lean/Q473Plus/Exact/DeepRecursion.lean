import Q473Plus.Exact.DeepFinite
import Q473Plus.Exact.FreeDynkin
import Q473Plus.Surface.Ball
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology Q473Plus.Lie Q473Plus.Surface
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {A G : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [FiniteDimensional ℚ_[p] A] [Module.IsTorsionFree ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [NonarchimedeanAddGroup A]

private theorem expand_words {B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A} {M : Submodule ℤ_[p] A}
    {x y z : A} (hx : x ∈ M) (hy : y ∈ M)
    (word : higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 z) :
    higherWord B p M 0 z := by
  have le : Submodule.span ℤ_[p] {x,y} ≤ M := by
    apply Submodule.span_le.mpr
    intro a ha
    rcases (Set.mem_insert_iff.mp ha) with rfl | h
    · exact hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy
  obtain ⟨a,ha,c,hc,zs,hzs,tail⟩ := word
  exact ⟨a,le ha,c,le hc,zs,fun w hw => le (hzs w hw),tail⟩

set_option maxHeartbeats 1200000 in
theorem deep_recursion (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (ca : Continuous a)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (ref : FreeLieReferences p) :
    let X := matrixLog hr ∘ a
    let M := fun n => Submodule.span ℤ_[p] (X '' (towerGroup G n : Set G))
    ∀ᶠ n in atTop, (∀ x ∈ M n, ∀ y ∈ M n, B x y ∈ scaled (p : ℤ_[p]) 12 (M n)) →
      M (n+1) = bracketSpan B (M n) := by
  intro X M
  have jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z) := by
    intros; simp only [br]; noncomm_ring
  have cb : Continuous fun z : A × A => B z.1 z.2 := by simp only [br]; fun_prop
  obtain ⟨L,fg,op⟩ := standardLattice (p := p) (A := A)
  obtain ⟨I,J,P,hp,_,left,series,comm⟩ :=
    dynkinChart hr B br jac L fg op (free_dynkin hr B br ref)
  have near := (exp_matrixLog hr).and (matrixLog_tendsto hr hp)
  filter_upwards [shrink _ near,deep_inverse hr a ca (towerGroup G) shrink,
    deep_finite hr a shrink B cb,deep_step hr a ca shrink B (Ring.jacobson ℤ_[p]) le_rfl]
    with n hn inv finite step
  intro power
  let N := layer B (M n) 1
  have mem (g : G) (hg : g ∈ towerGroup G n) : X g ∈ M n := Submodule.subset_span ⟨g,hg,rfl⟩
  have le : M n ≤ P := Submodule.span_le.mpr (by rintro _ ⟨g,hg,rfl⟩;exact (hn g hg).2)
  have sub : N ≤ M n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨z,hz,eq⟩ := power x hx y hy
    exact eq ▸ (M n).smul_mem ((p : ℤ_[p])^12) hz
  have ex (g : G) (hg : g ∈ towerGroup G n) : exp (X g) = a g := (hn g hg).1
  apply step finite
  · intro g hg k hk hx hy
    have powN : ∀ x ∈ N, ∀ y ∈ N, B x y ∈ scaled (p : ℤ_[p]) 12 N :=
      fun _ u _ v => bracket_action B (M n) (p : ℤ_[p]) jac power (sub u) v
    obtain ⟨w,t,f,he,half,sum,words⟩ := series _ (le (sub hx)) _ (le (sub hy))
    obtain ⟨z,hz,ez⟩ := productModulo B N finite jac powN _ _ w t hx hy half f sum
      (fun i => expand_words hx hy (words i))
    rw [ex g hg,ex k hk,← map_mul] at he
    have hw : w ∈ N := ez ▸ N.smul_mem (p : ℤ_[p]) hz
    change matrixLog hr (a (g*k)) - (X g + X k) ∈ N
    rw [he,left _ (le (sub (N.add_mem (N.add_mem hx hy) hw))),add_sub_cancel_left]
    exact hw
  · intro g hg k hk
    have hx := mem g hg
    have hy := mem k hk
    obtain ⟨w,f,eq,sum,words⟩ := comm _ (le hx) _ (le hy)
    have fg' : (scaled (p : ℤ_[p]) 1 N).FG := finite.map _
    obtain ⟨v,hv,ev⟩ := wordSeries B p (M n) jac power padicFactor
      (fun m => smul_right_injective _ (pow_ne_zero m (NeZero.ne _))) 0 f w
      (Submodule.isCompact_of_fg fg').isClosed sum (fun i => expand_words hx hy (words i))
    change (p : ℤ_[p])^(0+1) • v = w at ev
    rw [pow_one] at ev
    have hJ : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hw := Submodule.smul_mem_smul hJ (show v ∈ N from hv)
    rw [ev] at hw
    have ei (u : G) (hu : u ∈ towerGroup G n) : exp (-X u) = a u⁻¹ := by
      rw [← ex u⁻¹ ((towerGroup G n).inv_mem hu)]
      exact congrArg exp (inv.2 u hu).symm
    rw [ei g hg,ei k hk,ex g hg,ex k hk,← map_mul,← map_mul,← map_mul,← commutatorElement_def] at eq
    have z : B (X g) (X k) + w ∈ N := N.add_mem
      (Submodule.subset_span ⟨_,hx,_,hy,rfl⟩) (Submodule.smul_le_right hw)
    change B (X g) (X k) - matrixLog hr (a ⁅g,k⁆) ∈ Ring.jacobson ℤ_[p] • N
    rw [eq,left _ (le (sub z))]
    simpa using (Ring.jacobson ℤ_[p] • N).neg_mem hw
end Q473Plus.Exact
