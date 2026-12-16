import Q484.Local.ShiftSelection

namespace Q484.Local

open Finset

/-- FW p.80 supplies the intersection count in the premise. A codimension
one condition on k coordinates saves N² after normalization. -/
theorem torsion_relative_count {N a k g C m : ℕ} (hN : 0 < N)
    (ha : a + 1 ≤ g * k) (hm : m ≤ C * N ^ (2 * a)) :
    m * N ^ 2 ≤ C * (N ^ (2 * g)) ^ k := by
  refine (Nat.mul_le_mul_right _ hm).trans ?_
  rw [Nat.mul_assoc, ← pow_add, ← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by nlinarith))

theorem incidence_dimension_gap {g : ℕ} (hg : 0 < g) :
    g + (g + 1) * (g - 1) + 1 = g * (g + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def incidenceSamples (K : Finset I) (bad : Finset (↥K → G)) : Finset (I → G) :=
  univ.filter fun f => (fun i : ↥K => f i.val) ∈ bad

theorem incidenceSamples_card (K : Finset I) (bad : Finset (↥K → G)) :
    (incidenceSamples K bad).card ≤ bad.card * Fintype.card G ^ (Fintype.card I - K.card) := by
  let split : ↥(incidenceSamples K bad) → ↥bad × (↥(Kᶜ) → G) :=
    fun f => (⟨fun i => f.val i.val, (mem_filter.mp f.property).2⟩, fun i => f.val i.val)
  have hinj : Function.Injective split := by
    intro f g h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ K
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨i, hi⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_compl.mpr hi⟩
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl]
    using Fintype.card_le_of_injective split hinj

/-- The fixed number of factors can be absorbed into C by summing their
intersection counts on each set of g+1 positions. -/
theorem incidence_union_count {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hG : Fintype.card G = N ^ (2 * g))
    (bad : ∀ K : Finset I, Finset (↥K → G))
    (hbad : ∀ K : Finset I, K.card = g + 1 →
      (bad K).card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ((powersetCard (g + 1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (bad K))).card * N ^ 2 ≤
      (Fintype.card I).choose (g + 1) * C * Fintype.card G ^ Fintype.card I := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  have each (K : Finset I) (hk : K ∈ powersetCard (g+1) (univ : Finset I)) :
      (incidenceSamples K (bad K)).card * N ^ 2 ≤ C * Fintype.card G ^ Fintype.card I := by
    have he := (mem_powersetCard.mp hk).2
    have hrel : (bad K).card * N ^ 2 ≤ C * Fintype.card G ^ K.card := by
      rw [hG, he]
      exact torsion_relative_count hN (incidence_dimension_gap hg).le (hbad K he)
    refine (Nat.mul_le_mul_right _ (incidenceSamples_card K (bad K))).trans ?_
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul_right _ hrel).trans ?_
    rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (card_le_univ K)]
  refine (Finset.sum_le_sum each).trans ?_
  simp only [sum_const, smul_eq_mul, card_powersetCard, card_univ, Nat.mul_assoc, le_refl]

/-- Three separate growth inequalities suffice, including a threshold
scale q with b q ≤ |G|. Taking q of order N^min(2,ε) absorbs the local
sublevel constant. -/
theorem selection_growth {L M N C g T c b q A : ℕ}
    (hN : 0 < N) (hq : 0 < q) (hL : 0 < L) (hc : c ≤ L)
    (hA : A * N ^ 2 ≤ L.choose (g+1) * C * M ^ L)
    (hb : b * q ≤ M)
    (hi : 3 * (L.choose (g+1) * C) < N ^ 2)
    (hp : 3 * (L * L) < M)
    (ht : 3 * (T * L.choose c) < q ^ c) :
    A + L * L * M ^ (L - 1) + T * (L.choose c * (b ^ c * M ^ (L - c))) < M ^ L := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hp
  have ha : 3 * A < M ^ L := by
    by_contra! hn
    apply (not_lt_of_ge (Nat.mul_le_mul_right (N ^ 2) hn))
    calc
      _ = 3 * (A * N ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 hA
      _ = 3 * (L.choose (g+1) * C) * M ^ L := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hi (pow_pos hM L)
      _ = _ := by ring
  have hp' := Nat.mul_lt_mul_of_pos_right hp (pow_pos hM (L - 1))
  rw [← pow_succ', Nat.sub_add_cancel hL, Nat.mul_assoc 3] at hp'
  have ht' : 3 * (T * (L.choose c * (b ^ c * M ^ (L - c)))) < M ^ L := by
    by_cases hz : b ^ c = 0
    · rw [hz, zero_mul, mul_zero, mul_zero, mul_zero]
      exact pow_pos hM _
    calc
      _ = 3 * (T * L.choose c) * (b ^ c * M ^ (L - c)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos (Nat.pos_of_ne_zero hz) (pow_pos hM _))
      _ = (b*q)^c * M ^ (L - c) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb c)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hc]
  omega

/-- Use a common scale w. If w is a sufficiently small fixed power of N,
then L and the fixed coefficients are bounded by w, the test count by w^t,
and q dominates w². Thus any c > t works. -/
theorem incidence_growth_powers {w L g C N T t c q M : ℕ}
    (hw : 1 < w) (hL : L ≤ w) (hC : 3*C ≤ w) (h3 : 3 ≤ w)
    (hN : w^(g+2) < N^2) (hM : w^3 < M)
    (hT : 3*T ≤ w^t) (ht : t < c) (hq : w^2 ≤ q) :
    3 * (L.choose (g+1) * C) < N^2 ∧ 3 * (L*L) < M ∧
    3 * (T * L.choose c) < q^c := by
  have hchoose (k : ℕ) : L.choose k ≤ w^k :=
    (Nat.choose_le_pow L k).trans (Nat.pow_le_pow_left hL k)
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = L.choose (g+1) * (3*C) := by ring
      _ ≤ _ := Nat.mul_le_mul (hchoose _) hC
      _ = w^(g+2) := by rw [pow_succ w (g+1)]
      _ < _ := hN
  · exact lt_of_le_of_lt ((Nat.mul_le_mul h3 (Nat.mul_le_mul hL hL)).trans
      (by exact le_of_eq (by ring : w * (w*w) = w^3))) hM
  · calc
      _ = 3*T * L.choose c := by ring
      _ ≤ _ := Nat.mul_le_mul hT (hchoose c)
      _ = w^(t+c) := (pow_add _ _ _).symm
      _ < w^(2*c) := pow_lt_pow_right₀ hw (by omega)
      _ = (w^2)^c := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hq c

section
variable {T : Type*} [Nonempty I] [AddCommGroup G] [DecidableEq T]

theorem select_from_intersections {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hG : Fintype.card G = N ^ (2 * g))
    (loci : ∀ K : Finset I, Finset (↥K → G))
    (hbad : ∀ K : Finset I, K.card = g + 1 →
      (loci K).card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1))))
    (tests : Finset T) (bad : T → Finset G) (c b d q : ℕ)
    (hb : ∀ t ∈ tests, (bad t).card ≤ b)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hbq : b * q ≤ Fintype.card G)
    (hi : 3 * ((Fintype.card I).choose (g+1) * C) < N ^ 2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card G)
    (ht : 3 * (tests.card * (Fintype.card I).choose c) < q ^ c) :
    let incidence := (powersetCard (g + 1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (loci K))
    ∃ f : I → G, f ∉ incidence ∧ Function.Injective f ∧
      (∀ t ∈ tests, (univ.filter fun i => f i ∈ bad t).card < c) ∧
      ∀ U : Finset G, ∃ (R : Finset G) (blocks : Finset (Finset G)),
        R ⊆ U ∧ R.card * d < Fintype.card G ∧
        (∀ y ∈ U, y ∈ R ∨ ∃ B ∈ blocks, y ∈ B) ∧
        (∀ B ∈ blocks, B ⊆ U ∧ Disjoint B R ∧ Fintype.card I ≤ B.card * d ∧
          B.card ≤ Fintype.card I ∧ ∃ x : G, ∀ y ∈ B, ∃ i : I, x + f i = y) ∧
        (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) := by
  intro incidence
  exact select_shifts_and_partition incidence tests bad c b d hb
    (selection_growth hN hq Fintype.card_pos hc
      (incidence_union_count hN hg hG loci hbad) hbq hi hp ht)

end
end Q484.Local

