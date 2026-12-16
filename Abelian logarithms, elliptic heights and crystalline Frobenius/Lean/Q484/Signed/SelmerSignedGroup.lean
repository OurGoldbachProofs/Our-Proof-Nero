import Q484.Signed.KummerCanonical
import Q484.Signed.TateDirect
import Q484.Signed.KummerNormalize

namespace Q484.Signed
noncomputable section

section Away
variable {G M ι : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (N : Subgroup G) (vp : ι) (res : ∀ v, D v →* G) (inc : ∀ v, M →+ L v)

def selmerAwayRes (v : {v : ι // v ≠ vp}) :
    N.comap (res v.val) →* N where
  toFun g := ⟨res v.val g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

def selmerAwayGroup : AddSubgroup (N → M) :=
  kummerTrivialSubgroup (D := fun v : {v : ι // v ≠ vp} => ↥(N.comap (res v.val)))
    (L := fun v => L v.val) (selmerAwayRes N vp res) (fun v => inc v.val)

theorem selmerAwayGroup_le
    (equiv : ∀ v (g : D v) m, inc v (res v g • m) = g • inc v m) :
    (signedCoboundary N M).range ≤ selmerAwayGroup N vp res inc := by
  unfold selmerAwayGroup
  apply signedCoboundary_le_kummerTrivialSubgroup
  intro v g m
  exact equiv v.val g.val m

theorem selmerAwayGroup_restrict (c : G → M) (hc : kummerLocallyTrivial res inc c) :
    (fun k : N => c k) ∈ selmerAwayGroup N vp res inc := by
  intro v
  obtain ⟨x,hx⟩ := hc v.val
  exact ⟨x, fun g => hx g.val⟩

end Away

variable {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    {J : Type*} [AddCommGroup J]

theorem selmerSignedPairing (p : ℕ) [Fact p.Prime]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j) :
    ∃ tate : J →+ DirectLimit U up →+ AddCircle (1 : ℚ),
      ∀ n j u, tate j (tateInc up n u) = kummerCircle p n (f n (proj n j) u) := by
  have transport (n m : ℕ) (h : n ≤ m) (j : J) (u : U n) :
      kummerCirclePair p m (f m) (proj m j) (up n m h u) =
        kummerCirclePair p n (f n) (proj n j) u := by
    induction h with
    | refl => rw [DirectedSystem.map_self' up u]
    | @step m h ih =>
      rw [← DirectedSystem.map_map' up h (Nat.le_succ _) u,
        kummerCirclePair_adj p m (f m) (f (m+1))
          (up m (m+1) (Nat.le_succ m)) (down m) (adj m), compat]
      exact ih
  exact tateDirectPairing (V := fun _ => J) up
    (fun _ _ _ => AddMonoidHom.id J) (fun _ => AddMonoidHom.id J)
    (fun n => (kummerCirclePair p n (f n)).comp (proj n))
    transport (fun _ _ _ _ => rfl)

variable {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])

def selmerSignedCocycles
    (hadd : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b) : AddSubgroup (N → M) where
  carrier := {b | b ∈ signedCocycles N M ∧ b ∈ away ∧
    ∀ j : LinearMap.ker col, tate j.val (locInf b) = 0}
  zero_mem' := by
    have hz := hadd 0 0 (signedCocycles N M).zero_mem (signedCocycles N M).zero_mem
    rw [zero_add] at hz
    have h0 : locInf 0 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    exact ⟨(signedCocycles N M).zero_mem, away.zero_mem, fun j => by rw [h0,map_zero]⟩
  add_mem' := by
    rintro a b ⟨ha,aa,ta⟩ ⟨hb,ab,tb⟩
    refine ⟨(signedCocycles N M).add_mem ha hb, away.add_mem aa ab, fun j => ?_⟩
    rw [hadd a b ha hb,map_add,ta j,tb j,zero_add]
  neg_mem' := by
    rintro a ⟨ha,aa,ta⟩
    have hn := (signedCocycles N M).neg_mem ha
    refine ⟨hn, away.neg_mem aa, fun j => ?_⟩
    have eq := hadd a (-a) ha hn
    rw [add_neg_cancel] at eq
    have hz := hadd 0 0 (signedCocycles N M).zero_mem (signedCocycles N M).zero_mem
    rw [zero_add] at hz
    have h0 : locInf 0 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    have e := congrArg (tate j.val) eq
    rw [h0,map_zero,map_add,ta j,zero_add] at e
    exact e.symm

def selmerSignedGroup
    (hadd : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b) :
    AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range) :=
  (selmerSignedCocycles away locInf tate col hadd).map
    (QuotientAddGroup.mk' (signedCoboundary N M).range)

theorem selmerSignedGroup_iff [ContinuousSMul N M]
    (ha : (signedCoboundary N M).range ≤ away)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0) (b : N → M) :
    QuotientAddGroup.mk b ∈ selmerSignedGroup away locInf tate col hloc ↔
      Continuous b ∧ (∀ g h, b (g*h) = b g + g • b h) ∧ b ∈ away ∧
        ∀ j : LinearMap.ker col, tate j.val (locInf b) = 0 := by
  have h : (signedCoboundary N M).range ≤ selmerSignedCocycles away locInf tate col hloc := by
    rintro _ ⟨m,rfl⟩
    exact ⟨signedCoboundary_le_cocycles N M ⟨m,rfl⟩, ha ⟨m,rfl⟩, fun j => by rw [hz,map_zero]⟩
  unfold selmerSignedGroup
  rw [signed_mk_mem_map_iff _ h]
  exact and_assoc

theorem selmerSignedGroup_layers [ContinuousSMul N M]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (proj : ∀ n, J →+ V n) (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (loc : (N → M) → DirectLimit U up)
    (hadd : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      loc (a + b) = loc a + loc b)
    (pair : J →+ DirectLimit U up →+ AddCircle (1 : ℚ))
    (ht : ∀ n j u, pair j (tateInc up n u) = kummerCircle p n (f n (proj n j) u))
    (ha : (signedCoboundary N M).range ≤ away)
    (hz : ∀ m, loc (signedCoboundary N M m) = 0) (b : N → M) :
    QuotientAddGroup.mk b ∈ selmerSignedGroup away loc pair col hadd ↔
      Continuous b ∧ (∀ g h, b (g*h) = b g + g • b h) ∧ b ∈ away ∧
        ∀ n u, tateInc up n u = loc b →
          ∀ j : LinearMap.ker col, f n (proj n j.val) u = 0 := by
  rw [selmerSignedGroup_iff away loc hadd pair col ha hz]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h n u hu j
    have he := h j
    rw [← hu,ht] at he
    apply kummerNormalize_injective p n
    rw [map_zero]
    exact Subtype.ext he
  · intro h j
    obtain ⟨n,u,hu⟩ := tateInc_cover up (loc b)
    rw [← hu,ht,h n u hu j,map_zero]

end
end Q484.Signed
