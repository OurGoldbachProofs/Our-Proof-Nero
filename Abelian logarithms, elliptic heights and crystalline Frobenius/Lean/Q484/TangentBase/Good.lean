import Q484.Spread.ChartRestriction
import Q484.TangentBase.Chart
import Q484.TangentBase.Lift
import Q484.TangentBase.Dual

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread
namespace Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    {B : Over (Spec (.of L))} {d : fieldSource L ⟶ B}
    {ρ : Type} [Fintype ρ]
    (π : B.left ⟶ A.left) (h₀ : d.left ≫ π = fieldSpecMap K L ≫ e.left)
    (hp : IsPullback π B.hom A.hom (fieldSpecMap K L))

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

include hp in
theorem eval_bijective_pull (x : ρ → Lie.localRing A e)
    (hx : Function.Bijective (fun v : lieSpace A e => fun i => Lie.eval A e v (x i))) :
    Function.Bijective (fun w : lieSpace B d => fun i => Lie.eval B d w (localPull π h₀ (x i))) := by
  let Φ := fun w : lieSpace B d => (lieDualPoint w).comp (localPull π h₀)
  have hf (w : lieSpace B d) (a : Lie.localRing A e) :
      (Φ w a).fst = algebraMap K L (Lie.augmentation A e a) :=
    localPull_augmentation π h₀ a
  have hc (w : lieSpace B d) (k : K) :
      Φ w (Lie.constants A e k) = TrivSqZeroExt.inl (algebraMap K L k) := by
    change lieDualPoint w (localPull π h₀ (Lie.constants A e k)) = _
    rw [localPull_constants π h₀ hp.w]
    let D : Derivation L (Lie.localRing B d) L := w
    exact TrivSqZeroExt.ext (Lie.augmentation_constants B d _) (D.map_algebraMap _)
  constructor
  · intro v w h
    have hh := dual_ext x hx (Φ v) (Φ w) (hf v) (hc v) (hf w) (hc w) (fun i => congrFun h i)
    apply tangent_restrict_injective π h₀ hp
    intro a
    exact congrArg (fun r : Lie.localRing A e →+* DualNumber L => (r a).snd) hh
  · intro z
    obtain ⟨φ, hf', hc', hφ⟩ := dual_exists x hx z
    obtain ⟨w, hw⟩ := lift_dual π h₀ hp φ hf' hc'
    refine ⟨w, funext fun i => ?_⟩
    exact (congrArg (fun r : Lie.localRing A e →+* DualNumber L =>
      (r (x i)).snd) hw).trans (hφ i)

include hp in
theorem chartGood_pull (C : RegularChart A e ρ) (h : chartGood C) :
    chartGood (pullChart C π h₀) := by
  constructor
  · intro i
    rw [evalK_pull C π h₀ e d h₀ C.he (pullChart C π h₀).he i, h.1 i, map_zero]
  · have he : (pullChart C π h₀).germ = fun i => localPull π h₀ (C.germ i) :=
      funext fun i => (localPull_germ C π h₀ i).symm
    change Function.Bijective (fun w : lieSpace B d => fun i =>
      Lie.eval B d w ((pullChart C π h₀).germ i))
    rw [he]
    exact eval_bijective_pull π h₀ hp C.germ h.2

theorem baseChart_good (L : Type) [Field L] [Algebra K L] (C : RegularChart A e ρ)
    (h : chartGood C) : chartGood (baseChart L C) :=
  chartGood_pull (baseProj A L) (baseOrigin_proj L e)
    (IsPullback.of_hasPullback A.hom (fieldSpecMap K L)) C h

end
end Q484.TangentBase
