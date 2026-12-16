import Q473Plus.Surface.Ball

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Exact Q473Plus.Lie Q473Plus.Cad
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {A I J : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ]

set_option maxHeartbeats 700000 in
theorem closed_exp_step (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : I → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (comm : ∀ x ∈ P, ∀ y ∈ P, ∃ (w : A) (f : J → A),
      exp x * exp y * exp (-x) * exp (-y) = exp (B x y + w) ∧
      HasSum f w ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (U : Subgroup Aˣ) (M : Submodule ℤ_[p] A) (fg : M.FG) (le : M ≤ P)
    (power : ∀ x ∈ M, ∀ y ∈ M, B x y ∈ scaled (p : ℤ_[p]) 12 M)
    (mem : ∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) :
    (fun g : Aˣ => matrixLog hr g.val) ''
      ((⁅U,U⁆ : Subgroup Aˣ).topologicalClosure : Set Aˣ) = (bracketSpan B M : Set A) := by
  let N := layer B M 1
  have finite : N.FG := by
    have h := Submodule.FG.map₂ B fg fg
    rw [Submodule.map₂_eq_span_image2] at h
    exact h
  have sub : N ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨z,hz,eq⟩ := power x hx y hy
    exact eq ▸ M.smul_mem ((p : ℤ_[p])^12) hz
  have power' : ∀ x ∈ N, ∀ y ∈ N, B x y ∈ scaled (p : ℤ_[p]) 12 N :=
    fun _ hx _ hy => bracket_action B M (p : ℤ_[p]) jac power (sub hx) hy
  obtain ⟨V,cv,mv,logv⟩ := exp_lattice hr B jac P small left series N finite (sub.trans le) power'
  let H := (⁅U,U⁆ : Subgroup Aˣ).topologicalClosure
  have inv (x : A) (hx : x ∈ M) : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl x).neg_right
      (small x (le hx)) (small _ (le (M.neg_mem hx))),add_neg_cancel,exp_zero]
  have lift (x : A) (hx : x ∈ M) : ∃ g ∈ U, g.val = exp x := by
    let g : Aˣ := ⟨exp x,exp (-x),inv x hx,by simpa using inv _ (M.neg_mem hx)⟩
    exact ⟨g,(mem g).mpr ⟨x,hx,rfl⟩,rfl⟩
  have inverse (g : Aˣ) (x : A) (hx : x ∈ M) (e : g.val = exp x) : (g⁻¹).val = exp (-x) := by
    have h := inv x hx
    rw [← e] at h
    exact (g.inv_mul_cancel_left (exp (-x))).symm.trans (by rw [h,mul_one]) |>.symm
  have calcComm (g k : Aˣ) (x y : A) (hx : x ∈ M) (hy : y ∈ M)
      (ex : g.val = exp x) (ey : k.val = exp y) :
      ∃ z ∈ N, exp z = (⁅g,k⁆ : Aˣ).val ∧ B x y - z ∈ Ring.jacobson ℤ_[p] • N := by
    obtain ⟨w,f,eq,sum,words⟩ := comm x (le hx) y (le hy)
    have fg' : (scaled (p : ℤ_[p]) 1 N).FG := finite.map _
    obtain ⟨v,hv,ev⟩ := wordSeries B p M jac power padicFactor
      (fun n => smul_right_injective _ (pow_ne_zero n (NeZero.ne _))) 0 f w
      (Submodule.isCompact_of_fg fg').isClosed sum (fun i => larger_words hx hy (words i))
    change (p : ℤ_[p])^(0+1) • v = w at ev
    rw [pow_one] at ev
    have hJ : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hw := Submodule.smul_mem_smul hJ (show v ∈ N from hv)
    rw [ev] at hw
    refine ⟨B x y+w,N.add_mem (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
      (Submodule.smul_le_right hw),?_,?_⟩
    · rw [commutatorElement_def,Units.val_mul,Units.val_mul,Units.val_mul,
        inverse g x hx ex,inverse k y hy ey,ex,ey,eq]
    · simpa using (Ring.jacobson ℤ_[p] • N).neg_mem hw
  have incl : H ≤ V := by
    apply Subgroup.topologicalClosure_minimal _ _ cv
    apply Subgroup.commutator_le.mpr
    intro g hg k hk
    obtain ⟨x,hx,ex⟩ := (mem g).mp hg
    obtain ⟨y,hy,ey⟩ := (mem k).mp hk
    obtain ⟨z,hz,e,_⟩ := calcComm g k x y hx hy ex.symm ey.symm
    exact (mv _).mpr ⟨z,hz,e⟩
  have span : Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ)) = N := by
    have h := exactBracket B (M : Set A)
      ((fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ)) (Ring.jacobson ℤ_[p]) le_rfl
    rw [Submodule.span_eq] at h
    apply h finite
    · rintro _ ⟨g,hg,rfl⟩
      change matrixLog hr g.val ∈ (N : Set A)
      rw [← logv]
      exact ⟨g,incl hg,rfl⟩
    · intro x hx y hy
      obtain ⟨g,hg,ex⟩ := lift x hx
      obtain ⟨k,hk,ey⟩ := lift y hy
      obtain ⟨z,hz,eq,err⟩ := calcComm g k x y hx hy ex ey
      refine ⟨z,⟨⁅g,k⁆,Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hg hk),?_⟩,err⟩
      exact (congrArg (matrixLog hr) eq.symm).trans (left _ (le (sub hz)))
  have back (g : Aˣ) (hg : g ∈ H) : exp (matrixLog hr g.val) = g.val := by
    obtain ⟨z,hz,ez⟩ := (mv g).mp (incl hg)
    rw [← ez,left _ (le (sub hz))]
  have gen := matrixGenerated (I := I) hr N finite (fun x hx => small _ (le (sub hx)))
    (fun x hx => left _ (le (sub hx))) B jac power' (by
      intro x hx y hy
      obtain ⟨w,t,f,eq,half,sum,words⟩ := series x (le (sub hx)) y (le (sub hy))
      exact ⟨w,t,f,eq,half,sum,fun i => larger_words hx hy (words i)⟩)
    (exponentialCompact N finite (fun x hx => small _ (le (sub hx))))
    H isClosed_closure back span
  have eq : H = V := Subgroup.ext fun g => (gen g).trans (mv g).symm
  change (fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ) = (N : Set A)
  rw [eq,logv]

end Q473Plus.Surface
