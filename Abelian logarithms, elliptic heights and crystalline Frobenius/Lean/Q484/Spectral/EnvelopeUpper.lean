import Q484.Spectral.OrdinaryEnvelope
import Q484.Spectral.OrdinaryInhabited
import Q484.Spectral.StarLogBound
import Q484.Spectral.StarRestriction

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {Γ : Type*} [Nonempty Γ]

theorem ordinaryCoordinate_upper (G : Γ → OrdinarySystem S) (p : S → ℝ × ℝ)
    (L : ℝ) (hL : 0 ≤ L) (metric : ∀ γ, wireMetric (G γ) p L)
    (D : S → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (X : (∀ i, D i) → ℝ) (γ : Γ) :
    L * (log ((G γ).value D (fun x => (X x : ℂ))) / log 2) ≤ siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
  obtain ⟨o⟩ := (G γ).nonempty
  have hd : 0 ≤ siteDiameter p :=
    (show 0 ≤ cartesianLength (p o) (p o) from sqrt_nonneg _).trans
      (length_le_siteDiameter p o o)
  refine starLogBound (G γ) D (fun x => (X x : ℂ))
    (fun s => (G γ).placed (fun b : Bool => if b then s else o) (fun _ => D s)
      (fun y => wireEnd (y false) (y true))) L _ hL hd
    ((G γ).starRestriction D o _) (fun s => (G γ).wireOne _ (D s)) ?_
  intro s
  have hc : (1 : ℝ) ≤ Fintype.card (D s) := by
    exact_mod_cast (show 1 ≤ Fintype.card (D s) from Fintype.card_pos)
  exact (metric γ o s (D s)).trans (mul_le_mul_of_nonneg_right
    (length_le_siteDiameter p o s) (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num))))

theorem ordinaryEnvelope_upper (G : Γ → OrdinarySystem S) (p : S → ℝ × ℝ)
    (L : ℝ) (hL : 0 ≤ L) (metric : ∀ γ, wireMetric (G γ) p L)
    (D : S → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (X : (∀ i, D i) → ℝ) :
    ordinaryEnvelope G L D X ≤ siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
  exact ciSup_le (ordinaryCoordinate_upper G p L hL metric D X)

theorem ordinaryCoordinate_le_envelope (G : Γ → OrdinarySystem S) (p : S → ℝ × ℝ)
    (L : ℝ) (hL : 0 ≤ L) (metric : ∀ γ, wireMetric (G γ) p L)
    (D : S → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (X : (∀ i, D i) → ℝ) (γ : Γ) :
    L * (log ((G γ).value D (fun x => (X x : ℂ))) / log 2) ≤ ordinaryEnvelope G L D X := by
  unfold ordinaryEnvelope
  exact le_ciSup (show BddAbove (Set.range fun ω => L *
      (log ((G ω).value D (fun x => (X x : ℂ))) / log 2)) from
    ⟨_, Set.forall_mem_range.mpr (ordinaryCoordinate_upper G p L hL metric D X)⟩) γ

end
end Q484.Spectral
