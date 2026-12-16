import Q484.Smooth.FourierActual
namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Compression Q484.Corners Matrix
open scoped Classical
set_option maxHeartbeats 2000000
variable {α β G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d N J k L side : ℕ} [NeZero N]

private theorem interior_origin (u v : ℕ) (x y : Fin N)
    (h : ((x.val : ℤ) + N * (u : ℤ) - (y.val + N * (v : ℤ))).natAbs ≤ L)
    (hs : 0 < side) (lo : y.val / side * side + L ≤ y.val)
    (hi : y.val + L < min N ((y.val / side + 1) * side)) :
    (N : ℤ) * u + x.val - (x.val % side : ℕ) = (N : ℤ) * v + y.val - (y.val % side : ℕ) := by
  have huv : u = v := by
    rcases lt_trichotomy u v with h' | h' | h'
    · have hh := Nat.mul_le_mul_left N (show u+1 ≤ v from h')
      rw [Nat.mul_add, Nat.mul_one] at hh
      have h₁ : (N:ℤ)*u + N ≤ (N:ℤ)*v := by exact_mod_cast hh
      omega
    · exact h'
    · have hh := Nat.mul_le_mul_left N (show v+1 ≤ u from h')
      rw [Nat.mul_add, Nat.mul_one] at hh
      have h₁ : (N:ℤ)*v + N ≤ (N:ℤ)*u := by exact_mod_cast hh
      omega
  subst u
  have hd : x.val / side = y.val / side :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (show x.val < (y.val / side + 1) * side by omega)))
      ((Nat.le_div_iff_mul_le hs).mpr (by omega))
  have hx := Nat.mod_add_div x.val side
  rw [hd] at hx
  have hy := Nat.mod_add_div y.val side
  omega

theorem localized_support (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d)
    (B : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hB : ∀ r a b, B r a b ≠ 0 → ∀ i,
      (((q r a.2 i).val : ℤ) + N * (a.1.val i : ℤ) -
       ((q r b.2 i).val + N * (b.1.val i : ℤ))).natAbs ≤ L)
    (hs : 0 < side) (x y : (α × β → JetIndex d J) × (Fin k → Fin N))
    (hy : y.2 ∉ fourierBad N side L)
    (h : (jointMatrix B).submatrix (jetBoxEquiv q hq e J) (jetBoxEquiv q hq e J) x y ≠ 0) :
    subboxOrigin e side x = subboxOrigin e side y := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  let r := ((e i).1,(e i).2.1)
  have hn : B r (jetBoxEquiv q hq e J x r) (jetBoxEquiv q hq e J y r) ≠ 0 := by
    intro hz
    apply h
    simp only [Matrix.submatrix_apply, jointMatrix, piMatrix_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ r) hz
  have hb : (fullJetLift q (jetBoxEquiv q hq e J x) (e i) -
      fullJetLift q (jetBoxEquiv q hq e J y) (e i)).natAbs ≤ L := hB r _ _ hn (e i).2.2
  rw [jetBox_lift, jetBox_lift] at hb
  simp only [boxPosition, jetOrigin] at hb
  have hi : ¬ ((y.2 i).val < (y.2 i).val / side * side + L ∨
      min N (((y.2 i).val / side + 1) * side) ≤ (y.2 i).val + L) :=
    fun hh => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hh⟩)
  simp only [subboxOrigin, e.symm_apply_apply, jetOrigin]
  apply interior_origin (L := L) _ _ _ _ _ hs (by omega) (by omega)
  omega
end Q484.ExtensionsFull

