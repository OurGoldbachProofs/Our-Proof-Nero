import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

variable {S J : Type} [Fintype S] [Fintype J]

theorem probeZeroExtension (P : OrdinarySystem S) {D E : S → Type}
    [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (f : ∀ i, D i → E i) (hf : ∀ i, Function.Injective (f i))
    (V : (∀ i, D i) → ℂ) (W : (∀ i, E i) → ℂ)
    (hon : ∀ x, W (fun i => f i (x i)) = V x)
    (hoff : ∀ y i, (∀ z, f i z ≠ y i) → W y = 0) :
    P.value E W = P.value D V := by
  let M : ∀ i, Matrix (E i) (D i) ℂ := fun i y x => if f i x = y then 1 else 0
  have he : contractSites M V = W := by
    funext y
    unfold contractSites
    by_cases h : ∀ i, ∃ z, f i z = y i
    · choose x hx using h
      rw [Finset.sum_eq_single x]
      · simpa [M, hx] using ((hon x).symm.trans (congrArg W (funext hx)))
      · intro z _ hz
        obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, f i (z i) = y i from
          fun ha => hz (funext fun i => hf i ((ha i).trans (hx i).symm)))
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi]), zero_mul]
      · simp
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [hoff y i (not_exists.mp hi)]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, not_exists.mp hi (z i)]),
        zero_mul]
  refine le_antisymm (he ▸ P.mono E D M V) ?_
  have h := P.pullback_le (D := D) (E := E) f W
  rw [show (fun x : ∀ i, D i => W (fun i => f i (x i))) = V from funext hon] at h
  exact h

def mixedBlockTensor {d : J → S → Type} (V : ∀ j, (∀ i, d j i) → ℂ)
    (x : ∀ i, Σ j, d j i) : ℂ :=
  ∑ j, if h : ∀ i, (x i).1 = j then
    V j (fun i => cast (congrArg (fun k => d k i) (h i)) (x i).2) else 0

theorem probeMixedAdd (P : OrdinarySystem S) (d : J → S → Type)
    [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → ℂ) :
    P.value (fun i => Σ j, d j i) (mixedBlockTensor (d := d) V) =
      ∑ j, P.value (d j) (V j) := by
  let D := fun i => Σ j, d j i
  let W : J → (∀ i, D i) → ℂ := fun j x =>
    if h : ∀ i, (x i).1 = j then
      V j (fun i => cast (congrArg (fun k => d k i) (h i)) (x i).2) else 0
  have hw (j : J) : P.value D (W j) = P.value (d j) (V j) := by
    refine probeZeroExtension P (D := d j) (E := D) (fun _ z => ⟨j, z⟩)
      (fun _ _ _ h => eq_of_heq (Sigma.mk.inj h).2) (V j) (W j) ?_ ?_
    · intro x
      simp [W]
    · intro y i hi
      have hn : ¬ ∀ k, (y k).1 = j := by
        intro h
        specialize h i
        generalize y i = a at h hi
        obtain ⟨k, z⟩ := a
        change k = j at h
        subst k
        exact hi z rfl
      simp [W, hn]
  have hb : P.value (fun i => J × D i) (blockTensor (d := D) W) =
      P.value D (mixedBlockTensor (d := d) V) := by
    refine probeZeroExtension P (D := D) (E := fun i => J × D i)
      (fun _ z => (z.1, z)) (fun _ _ _ h => congrArg Prod.snd h)
      (mixedBlockTensor (d := d) V) (blockTensor (d := D) W) ?_ ?_
    · intro x
      unfold blockTensor mixedBlockTensor
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ∀ i, (x i).1 = j <;> simp [W, h]
    · intro y i hi
      unfold blockTensor
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : ∀ k, (y k).1 = j
      · have hn : ¬ ∀ k, (y k).2.1 = j := fun h' =>
          hi (y i).2 (Prod.ext ((h' i).trans (h i).symm) rfl)
        simp [W, hn]
      · simp [h]
  exact hb.symm.trans ((P.add D J W).trans (Finset.sum_congr rfl fun j _ => hw j))

end
end Q484.Tensor
