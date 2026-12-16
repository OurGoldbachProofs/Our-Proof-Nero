import Q484.Spectral.SystemIncidence
import Q484.Spectral.WireStep
import Q484.Spectral.Nonnegative
import Q484.Spectral.FullComparison

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S]

def ordinaryEnvelope {Γ : Type*} (G : Γ → OrdinarySystem S) (L : ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (X : (∀ i, D i) → ℝ) : ℝ :=
  ⨆ γ, L * (log ((G γ).value D (fun x => (X x : ℂ))) / log 2)

theorem ordinaryEnvelope_nonneg {Γ : Type*} [Nonempty Γ] (G : Γ → OrdinarySystem S)
    (L : ℝ) (hL : 0 ≤ L) (D : S → Type) [∀ i, Fintype (D i)]
    (X : (∀ i, D i) → ℝ) (hx : X ≠ 0) : 0 ≤ ordinaryEnvelope G L D X := by
  have h : (fun x => (X x : ℂ)) ≠ 0 := by
    intro e
    apply hx
    funext x
    exact Complex.ofReal_injective (by simpa using congrFun e x)
  unfold ordinaryEnvelope
  by_cases b : BddAbove (Set.range fun γ => L * (log ((G γ).value D
      (fun x => (X x : ℂ))) / log 2))
  · exact supremum_nonneg (S := S) (d := D) _ h (fun γ => (G γ).value D)
      (fun γ => (G γ).value (fun _ => Unit)) (fun γ => (G γ).mono _ D)
      (fun γ => (G γ).unit) L hL b
  · exact le_of_eq (Real.sSup_of_not_bddAbove b).symm

private theorem placedOne {I : Type} [Fintype I] (G : OrdinarySystem S) (p : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ) (h : T ≠ 0) :
    1 ≤ G.placed p D T := by
  unfold OrdinarySystem.placed
  refine ordinary_one_le _ ?_ _ (G.value (fun _ => Unit)) (G.mono _ _) G.unit
  intro e
  apply h
  funext y
  simpa [incidenceTensor] using congrFun e (incidenceEquiv p D y)

theorem OrdinarySystem.wireOne (G : OrdinarySystem S) (p : Bool → S)
    (A : Type) [Fintype A] [Nonempty A] :
    1 ≤ G.placed p (fun _ => A) (fun y => wireEnd (y false) (y true)) := by
  refine placedOne G p _ _ ?_
  intro e
  have h := congrFun e (fun _ => Classical.arbitrary A)
  simp [wireEnd] at h
def siteDiameter (p : S → ℝ × ℝ) :=
  sSup (Set.range fun ij : S × S => cartesianLength (p ij.1) (p ij.2))

theorem length_le_siteDiameter (p : S → ℝ × ℝ) (i j : S) :
    cartesianLength (p i) (p j) ≤ siteDiameter p :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

def wireMetric (G : OrdinarySystem S) (p : S → ℝ × ℝ) (L : ℝ) : Prop :=
  ∀ (i j : S) (A : Type) [Fintype A] [Nonempty A],
    L * (log (G.placed (fun b : Bool => if b then j else i) (fun _ => A)
      (fun y => wireEnd (y false) (y true))) / log 2) ≤
        cartesianLength (p i) (p j) * (log (Fintype.card A) / log 2)

end
end Q484.Spectral


