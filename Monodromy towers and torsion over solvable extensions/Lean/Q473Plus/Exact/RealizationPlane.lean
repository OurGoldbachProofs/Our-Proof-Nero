import Q473Plus.Exact.RealizationIntegral

namespace Q473Plus.Exact.Words

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The two generators e_last + f_first and e_middle in the reduction of T. -/
def planeMap (first last middle : Fin n) :
    (K × K) →+ ((Fin n → K) × (Fin n → K)) where
  toFun z := (fun i => (if i = last then z.1 else 0) + if i = middle then z.2 else 0,
    fun j => if j = first then z.1 else 0)
  map_zero' := by ext <;> simp
  map_add' := by
    intro x y
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      split_ifs <;> abel

theorem plane_inj (first last middle : Fin n) (hm : middle ≠ last) :
    Function.Injective (planeMap (K := K) first last middle) := by
  intro x y h
  exact Prod.ext (by simpa [planeMap] using congrFun (congrArg Prod.snd h) first)
    (by simpa [planeMap,hm] using congrFun (congrArg Prod.fst h) middle)

theorem plane_index (K : Type*) [CommRing K] [Finite K]
    (first last middle : Fin n) (hm : middle ≠ last) :
    (planeMap (K := K) first last middle).range.index = Nat.card K ^ (2*n-2) := by
  let P := planeMap (K := K) first last middle
  have cardP : Nat.card P.range = Nat.card K ^ 2 := by
    have e : K × K ≃ P.range := Equiv.ofInjective P (plane_inj first last middle hm)
    rw [← Nat.card_congr e, Nat.card_prod, pow_two]
  have ambient : Nat.card ((Fin n → K) × (Fin n → K)) = Nat.card K ^ (2*n) := by
    letI := Fintype.ofFinite K
    simp [Nat.card_eq_fintype_card, Fintype.card_fun, two_mul, pow_add]
  have hn := first.isLt
  apply mul_right_cancel₀ (pow_ne_zero 2 (show Nat.card K ≠ 0 from Nat.card_pos.ne'))
  rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ 2 * n by omega), ← ambient]
  change P.range.index * _ = _
  rw [← cardP, AddSubgroup.index_mul_card]

theorem pullback_index {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (sur : Function.Surjective f) (H : AddSubgroup B) :
    (H.comap f).index = H.index := by
  let g := (QuotientAddGroup.mk' H).comp f
  have sg : Function.Surjective g := by
    intro x
    induction x using Quotient.inductionOn with
    | _ b =>
      obtain ⟨a,rfl⟩ := sur b
      exact ⟨a,rfl⟩
  have e : H.comap f = g.ker := by
    ext x
    change f x ∈ H ↔ (QuotientAddGroup.mk' H) (f x) = 0
    simp
  rw [e]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g sg).toEquiv

theorem twisted_index {A : Type*} [AddCommGroup A] {L D J : AddSubgroup A}
    (hL : J ≤ L) (hD : J ≤ D) (p t b : ℕ) (hp : 0 < p) (ht : n ≤ t)
    (hplane : L.index = p ^ (2*n-2)) (hdepth : D.index = p ^ (2*t))
    (hcorner : J.relIndex D = p ^ b) :
    J.relIndex L = p ^ (2*t - (2*n-2) + b) := by
  have e := (AddSubgroup.relIndex_mul_index hL).trans
    (AddSubgroup.relIndex_mul_index hD).symm
  rw [hplane,hdepth,hcorner,← pow_add] at e
  apply mul_right_cancel₀ (pow_ne_zero (2*n-2) hp.ne')
  rw [e, ← pow_add, show 2*t - (2*n-2) + b + (2*n-2) = b + 2*t by omega]

end Q473Plus.Exact.Words
