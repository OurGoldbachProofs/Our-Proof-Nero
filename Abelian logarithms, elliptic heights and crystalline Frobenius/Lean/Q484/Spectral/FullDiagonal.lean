import Q484.Spectral.StationNode
import Q484.Spectral.Nonnegative

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

def fullDiagonal {S : Type} (I : Set S) (D : Type)
    (x : ∀ i : S, i ∈ I → D) : ℂ :=
  if ∃ a : D, ∀ i (h : i ∈ I), x i h = a then 1 else 0

theorem fullDiagonal_ne_zero {S : Type} (I : Set S) (D : Type) [Nonempty D] :
    fullDiagonal I D ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty D›
  intro h
  have he := congrFun h (fun _ _ => a)
  rw [fullDiagonal, ite_eq_left (by exact ⟨a, fun _ _ => rfl⟩)] at he
  exact one_ne_zero he

theorem fullDiagonal_positive {S : Type} [Fintype S] [DecidableEq S] (P : OrdinarySystem S)
    (I : Set S) (D : Type) [Fintype D] [Nonempty D] :
    0 < P.value (fun i => i ∈ I → D) (fullDiagonal I D) := by
  exact zero_lt_one.trans_le (ordinary_one_le _ (fullDiagonal_ne_zero I D)
    (P.value (fun i => i ∈ I → D)) (P.value (fun _ => Unit)) (P.mono _ _) P.unit)

/-- ATG Theorem 1.1, shared-index value on a nonempty subset of the
sites. Only the logarithmic identity is needed as an external input. -/
def WholePlane.diagonals {Δ : Set (ℝ × ℝ) → ℝ} (P : WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (I : Set S), I.Nonempty →
    ∀ (D : Type) [Fintype D] [Nonempty D],
      Δ (Set.range p) * (log ((P.atSites S p hp ap).value
        (fun i => i ∈ I → D) (fullDiagonal I D)) / log 2) =
        Δ (p '' I) * (log (Fintype.card D) / log 2)

theorem StationFamily.diagonals_of_whole {s : ℕ} {U : ℝ} {Γ : Type*}
    (F : StationFamily s U Γ) (h : ∀ γ, (F.system γ).diagonals) (d t : ℕ) :
    F.diagonals d t := by
  intro γ e he hd
  let _ : Nonempty (edgeAlphabet d e) := Fintype.card_pos_iff.mp hd
  have heq : incidentDiagonal d e = fullDiagonal (edgeSupport e) (edgeAlphabet d e) := by
    funext x
    unfold incidentDiagonal fullDiagonal
    split_ifs <;> rfl
  dsimp only
  rw [heq]
  exact ⟨fullDiagonal_positive (F.chain γ) (edgeSupport e) (edgeAlphabet d e),
    h γ (ChainSites s) (chainPosition s U) (chainPosition_injective F.hs F.hu F.hsU)
      F.bounds.1 (edgeSupport e) he (edgeAlphabet d e)⟩

end
end Q484.Spectral
