import Q484.Spectral.SharedHypergraph
import Q484.Spectral.OrdinarySystem

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {s d t : ℕ}

instance edgeAlphabetFintype (d : ℕ) (e : SharedEdge s t) : Fintype (edgeAlphabet d e) := by
  rcases e with ⟨k, _ | j⟩
  · exact inferInstanceAs (Fintype (Fin d))
  · exact inferInstanceAs (Fintype (Fin 2))

abbrev incidentBasis (d : ℕ) (e : SharedEdge s t) (i : ChainSites s) :=
  i ∈ edgeSupport e → edgeAlphabet d e

variable {S : Type} [Fintype S] {D E : S → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

theorem OrdinarySystem.pullback_le (P : OrdinarySystem S) (f : ∀ i, D i → E i)
    (T : (∀ i, E i) → ℂ) :
    P.value D (fun x => T (fun i => f i (x i))) ≤ P.value E T := by
  let A : ∀ i, Matrix (D i) (E i) ℂ := fun i x y => if f i x = y then 1 else 0
  have h : contractSites A T = fun x => T (fun i => f i (x i)) := by
    funext x
    unfold contractSites
    rw [Finset.sum_eq_single (fun i => f i (x i))]
    · simp [A]
    · intro y _ hy
      have hn : ¬ ∀ i, f i (x i) = y i := fun h => hy (funext h).symm
      obtain ⟨i, hi⟩ := not_forall.mp hn
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, hi]), zero_mul]
    · simp
  rw [← h]
  exact P.mono D E A T

theorem OrdinarySystem.relabel (P : OrdinarySystem S) (f : ∀ i, D i ≃ E i)
    (T : (∀ i, E i) → ℂ) :
    P.value D (fun x => T (fun i => f i (x i))) = P.value E T := by
  apply le_antisymm (P.pullback_le (D := D) (E := E) (fun i => f i) T)
  simpa only [Equiv.apply_symm_apply] using
    P.pullback_le (D := E) (E := D) (fun i => (f i).symm)
      (fun x => T (fun i => f i (x i)))

theorem incidentProduct (P : OrdinarySystem (ChainSites s))
    (V : ∀ e : SharedEdge s t, ((i : ChainSites s) → incidentBasis d e i) → ℂ) :
    P.value (siteBasis s d t) (fun x => ∏ e, V e (fun i => incidentEquiv s d t i (x i) e)) =
      ∏ e, P.value (incidentBasis d e) (V e) := by
  rw [← P.mult (SharedEdge s t) (incidentBasis d) V]
  exact P.relabel (D := siteBasis s d t) (E := fun i => ∀ e : SharedEdge s t,
    incidentBasis d e i) (incidentEquiv s d t) (siteProduct V)

end
end Q484.Spectral
