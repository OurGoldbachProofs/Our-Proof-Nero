import Q484.Local.Incidence

namespace Q484.Local
open Finset
variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A]

def projectedIncidence (j : J) (bad : Finset (I → A)) : Finset (I → J → A) :=
  univ.filter fun f => (fun i => f i j) ∈ bad

lemma projectedIncidence_bound (j : J) (bad : Finset (I → A)) {N C : ℕ}
    (h : bad.card * N^2 ≤ C * Fintype.card A ^ Fintype.card I) :
    (projectedIncidence j bad).card * N^2 ≤ C * Fintype.card (J → A) ^ Fintype.card I := by
  let split : ↥(projectedIncidence j bad) → ↥bad × (↥(({j} : Finset J)ᶜ) → I → A) :=
    fun f => (⟨fun i => f.val i j, (mem_filter.mp f.property).2⟩, fun k i => f.val i k.val)
  have hinj : Function.Injective split := by
    intro f g he
    apply Subtype.ext
    funext i k
    by_cases hk : k = j
    · subst k
      exact congrFun (congrArg Subtype.val (congrArg Prod.fst he)) i
    · exact congrFun (congrFun (congrArg Prod.snd he) ⟨k,by simp [hk]⟩) i
  have hc := Fintype.card_le_of_injective split hinj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl,card_singleton] at hc
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  have hj := Fintype.card_pos_iff.mpr (⟨j⟩ : Nonempty J)
  rw [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hj, Fintype.card_fun,
    ← pow_mul, ← pow_mul, Nat.mul_comm (Fintype.card I)]

def productLoci (bad : J → Finset (I → A)) :=
  univ.biUnion fun j => projectedIncidence j (bad j)

theorem productLoci_count {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2 * g)) (hI : Fintype.card I = g+1)
    (bad : J → Finset (I → A))
    (hbad : ∀ j, (bad j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))) :
    (productLoci bad).card * N^2 ≤ Fintype.card J * C * Fintype.card (J → A) ^ (g+1) := by
  unfold productLoci
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul, ← hI]
  have each (j : J) (_ : j ∈ univ) := projectedIncidence_bound j (bad j) (N := N)
    (C := C) (by rw [hA,hI]; exact torsion_relative_count hN (incidence_dimension_gap hg).le (hbad j))
  refine (Finset.sum_le_sum each).trans ?_
  simp only [sum_const,smul_eq_mul,card_univ,Nat.mul_assoc,le_refl]

theorem product_incidence_union_count {N g C : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA : Fintype.card A = N ^ (2 * g))
    (bad : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (bad K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))) :
    ((powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (bad K)))).card * N^2 ≤
      (Fintype.card I).choose (g+1) * (Fintype.card J * C) *
        Fintype.card (J → A) ^ Fintype.card I := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  have each (K : Finset I) (hk : K ∈ powersetCard (g+1) (univ : Finset I)) :
      (incidenceSamples K (productLoci (bad K))).card * N^2 ≤
        (Fintype.card J * C) * Fintype.card (J → A) ^ Fintype.card I := by
    have he := (mem_powersetCard.mp hk).2
    have hrel := productLoci_count hN hg hA (by simpa using he : Fintype.card ↥K = g+1)
      (bad K) (hbad K he)
    refine (Nat.mul_le_mul_right _ (incidenceSamples_card K (productLoci (bad K)))).trans ?_
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul_right _ hrel).trans ?_
    rw [Nat.mul_assoc, ← pow_add, ← he, Nat.add_sub_of_le (card_le_univ K)]
  refine (Finset.sum_le_sum each).trans ?_
  simp only [sum_const,smul_eq_mul,card_powersetCard,card_univ,Nat.mul_assoc,le_refl]

end Q484.Local
