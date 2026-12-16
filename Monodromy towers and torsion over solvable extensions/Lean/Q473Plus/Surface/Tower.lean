import Q473Plus.Surface.ClosedExp

namespace Q473Plus.Surface
open NormedSpace Q473Plus.Exact Q473Plus.Lie Q473Plus.Cad
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {A I J : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ]

set_option maxHeartbeats 700000 in
theorem surface_exp_layers (hr : 0 < (expSeries ℚ_[p] A).radius)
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
    (D c a b : ℤ_[p]) (L r : ℕ) (hc : c ∣ (p : ℤ_[p])^L) (hb : c ∣ b)
    (large : 2*L+12 ≤ r)
    (ι : Matrix (Fin 4) (Fin 4) ℤ_[p] →ₗ[ℤ_[p]] A)
    (br : ∀ x y, B (ι x) (ι y) = ι (matBracket ℤ_[p] x y))
    (le : (scaledF D ((p : ℤ_[p])^L) c a b p r).map ι ≤ P) :
    ∃ U : Subgroup Aˣ, IsClosed (U : Set Aˣ) ∧
      (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ (scaledF D ((p : ℤ_[p])^L) c a b p r).map ι,
        exp x = g.val) ∧ (∀ n, closedLayer U n ≤ U) ∧
      ∀ n : ℕ, (fun g : Aˣ => matrixLog hr g.val) '' (closedLayer U n : Set Aˣ) =
        ((layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) c a b p r) n).map ι : Set A) := by
  let M := scaledF D ((p : ℤ_[p])^L) c a b p r
  have power : ∀ x ∈ M.map ι, ∀ y ∈ M.map ι, B x y ∈ scaled (p : ℤ_[p]) 12 (M.map ι) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := scaled_surface_depth D c a b (p : ℤ_[p]) L r 12 hc hb large
      (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
    change (p : ℤ_[p])^12 • z = matBracket ℤ_[p] x y at e
    refine ⟨ι z,⟨z,hz,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • ι z = B (ι x) (ι y)
    rw [br,← e,map_smul]
  have fg : M.FG := IsNoetherian.noetherian _
  obtain ⟨U,cu,mem,eq⟩ := exp_lattice hr B jac P small left series _ (fg.map ι) le power
  refine ⟨U,cu,mem,?_⟩
  have aux (n : ℕ) :
      let N := (layer (matBracket ℤ_[p]) M n).map ι
      N ≤ P ∧ (∀ x ∈ N, ∀ y ∈ N, B x y ∈ scaled (p : ℤ_[p]) 12 N) ∧
      closedLayer U n ≤ U ∧
      (fun g : Aˣ => matrixLog hr g.val) '' (closedLayer U n : Set Aˣ) = (N : Set A) := by
    induction n with
    | zero => exact ⟨le,power,le_rfl,eq⟩
    | succ n ih =>
      let T := layer (matBracket ℤ_[p]) M n
      let N := T.map ι
      obtain ⟨sub,pow,inc,logeq⟩ := ih
      have bm : bracketSpan B N = (bracketSpan (matBracket ℤ_[p]) T).map ι := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
          exact ⟨_,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,(br x y).symm⟩
        · apply Submodule.map_le_iff_le_comap.mpr
          apply Submodule.span_le.mpr
          rintro _ ⟨x,hx,y,hy,rfl⟩
          exact Submodule.subset_span ⟨ι x,⟨x,hx,rfl⟩,ι y,⟨y,hy,rfl⟩,br x y⟩
      have down : bracketSpan B N ≤ N := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩
        obtain ⟨z,hz,h⟩ := pow x hx y hy
        exact h ▸ N.smul_mem ((p : ℤ_[p])^12) hz
      have back (g : Aˣ) (hg : g ∈ closedLayer U n) : exp (matrixLog hr g.val) = g.val := by
        obtain ⟨z,hz,ez⟩ := (mem g).mp (inc hg)
        rw [← ez,left _ (le hz)]
      have rep (g : Aˣ) : g ∈ closedLayer U n ↔ ∃ x ∈ N, exp x = g.val := by
        constructor
        · intro hg
          refine ⟨_,?_,back g hg⟩
          change matrixLog hr g.val ∈ (N : Set A)
          change _ = (N : Set A) at logeq
          rw [← logeq]
          exact ⟨g,hg,rfl⟩
        · rintro ⟨x,hx,ex⟩
          obtain ⟨k,hk,ek⟩ := (show x ∈ (fun g : Aˣ => matrixLog hr g.val) ''
            (closedLayer U n : Set Aˣ) by rw [logeq]; exact hx)
          have kg : k = g := Units.ext ((back k hk).symm.trans ((congrArg exp ek).trans ex))
          exact kg ▸ hk
      have finite : T.FG := IsNoetherian.noetherian _
      have step := closed_exp_step hr B jac P small left series comm _ N (finite.map ι) sub pow rep
      dsimp only
      rw [show (layer (matBracket ℤ_[p]) M (n+1)).map ι = bracketSpan B N from bm.symm]
      refine ⟨down.trans sub,fun x hx y hy => bracket_action B N (p : ℤ_[p]) jac pow (down hx) hy,?_,step⟩
      apply Subgroup.topologicalClosure_minimal _ _ cu
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      rw [commutatorElement_def]
      exact U.mul_mem (U.mul_mem (U.mul_mem (inc hx) (inc hy)) (U.inv_mem (inc hx)))
        (U.inv_mem (inc hy))
  exact ⟨fun n => (aux n).2.2.1,fun n => (aux n).2.2.2⟩

end Q473Plus.Surface
