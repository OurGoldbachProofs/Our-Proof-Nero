import Q484.Spectral.ChainNetwork
import Q484.Spectral.WireStep
import Q484.Spectral.Incidence

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

def finalStation (hs : 0 < s) : Fin s := (⟨0,hs⟩ : Fin s).rev

theorem lastFactor_sum (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (z : ∀ i, transferInput s d C H i) :
    chainFactor M R L (.inr true) z =
      ∑ c : C, ∑ h : H, wireEnd (z (.inr (finalStation hs))).2.2 c *
        wireEnd (z (.inl (.inr (finalStation hs)))).2.2 h *
        L (z (.inl (.inl 1))).2.1 (c,h) := by
  rw [Finset.sum_eq_single ((z (.inr (finalStation hs))).2.2 : C)]
  · rw [Finset.sum_eq_single ((z (.inl (.inr (finalStation hs)))).2.2 : H)]
    · simp only [wireEnd, ite_true, one_mul]
      change L (z (.inl (.inl 1))).2.1
        (pathJoin (s := s) (C := C) (H := H) (fun i => (z i).2.2) 0) = _
      apply congrArg (L (z (.inl (.inl 1))).2.1)
      unfold pathJoin
      exact dite_eq_left (show (0 : Fin (s+1)).val < s from hs)
    · intro h _ hn
      simp [wireEnd, Ne.symm hn]
    · simp
  · intro c _ hn
    simp [wireEnd, Ne.symm hn]
  · simp

abbrev LastSites := Bool ⊕ Unit

def lastPlace (hs : 0 < s) : LastSites → ExtendedSites s
  | .inl false => .inr (finalStation hs)
  | .inl true => .inl (.inr (finalStation hs))
  | .inr _ => .inl (.inl 1)

def lastDim (C H E : Type) : LastSites → Type
  | .inl false => C
  | .inl true => H
  | .inr _ => E

instance lastDimFinite {E : Type} [Fintype E] : ∀ i, Fintype (lastDim C H E i)
  | .inl false => inferInstanceAs (Fintype C)
  | .inl true => inferInstanceAs (Fintype H)
  | .inr _ => inferInstanceAs (Fintype E)

def lastLeg (hs : 0 < s) :
    ∀ i, transferInput s d C H (lastPlace hs i) → lastDim C H (EndIndex s d) i
  | .inl false, z => z.2.2
  | .inl true, z => z.2.2
  | .inr _, z => z.2.1

def lastPair (c : C) (h : H) : ∀ i, lastDim C H (C × H) i
  | .inl false => c
  | .inl true => h
  | .inr _ => (c,h)

def lastWires (y : ∀ i, lastDim C H (C × H) i) : ℂ :=
  ∑ c : C, ∑ h : H, if y = lastPair c h then 1 else 0

def lastMaps (L : Matrix (EndIndex s d) (C × H) ℂ) :
    ∀ i, Matrix (lastDim C H (EndIndex s d) i) (lastDim C H (C × H) i) ℂ
  | .inl false => Matrix.of (wireEnd (I := C))
  | .inl true => Matrix.of (wireEnd (I := H))
  | .inr _ => L

theorem lastWires_contract (L : Matrix (EndIndex s d) (C × H) ℂ)
    (z : ∀ i, lastDim C H (EndIndex s d) i) :
    contractSites (lastMaps L) lastWires z =
      ∑ c : C, ∑ h : H, wireEnd (z (.inl false)) c * wireEnd (z (.inl true)) h *
        L (z (.inr ())) (c,h) := by
  unfold contractSites lastWires
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (lastPair c h)]
  · simp [Fintype.prod_sum_type, lastMaps, lastPair]
    exact Or.inl (mul_comm (wireEnd (z (.inl true)) h) (wireEnd (z (.inl false)) c))
  · intro y _ hy
    simp [hy]
  · simp

set_option maxHeartbeats 1000000 in
theorem lastFactorRestriction (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    contractSites (incidenceMap (lastPlace hs) (lastDim C H (EndIndex s d))
      (incidenceRead (E := transferInput s d C H) _ _ (lastLeg hs)))
      (incidenceTensor (lastPlace hs) (lastDim C H (EndIndex s d))
        (contractSites (lastMaps L) lastWires)) = chainFactor M R L (.inr true) := by
  funext z
  let read := incidenceRead (E := transferInput s d C H) (lastPlace hs)
    (lastDim C H (EndIndex s d)) (lastLeg hs)
  unfold contractSites
  rw [Finset.sum_eq_single (fun i => read i (z i))]
  · have one : (∏ i, incidenceMap (lastPlace hs) (lastDim C H (EndIndex s d))
        read i (z i) (read i (z i))) = 1 := by simp [incidenceMap]
    rw [one, one_mul]
    exact (lastWires_contract L (fun i => lastLeg hs i (z (lastPlace hs i)))).trans
      (lastFactor_sum hs M R L z).symm
  · intro y _ hy
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hy)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [incidenceMap, read] at hi ⊢; exact hi), zero_mul]
  · simp

end
end Q484.Spectral

