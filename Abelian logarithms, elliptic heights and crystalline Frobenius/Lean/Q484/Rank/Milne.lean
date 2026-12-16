import Q484.Geometry.Detector

namespace Q484.Rank

open Q484.Geometry

theorem inverse_multiple {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hs : Function.Surjective f) [Finite f.ker] :
    ∃ (n : ℕ) (u : Y →+ X), 0 < n ∧ ∀ x, u (f x) = n • x := by
  classical
  choose g hg using hs
  have same (a b : X) (hab : f a = f b) :
      Nat.card f.ker • a = Nat.card f.ker • b := by
    let k : f.ker := ⟨a - b, by rw [AddMonoidHom.mem_ker, map_sub, hab, sub_self]⟩
    have kill : Nat.card f.ker • k = 0 :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).mp (addOrderOf_dvd_natCard k)
    have hk := congrArg f.ker.subtype kill
    rw [map_nsmul, map_zero] at hk
    change Nat.card f.ker • (a - b) = 0 at hk
    rwa [smul_sub, sub_eq_zero] at hk
  let u : Y →+ X := {
    toFun := fun y => Nat.card f.ker • g y
    map_zero' := by
      rw [same (g 0) 0 (by rw [hg, map_zero]), smul_zero]
    map_add' := by
      intro a b
      rw [same (g (a + b)) (g a + g b) (by rw [hg, map_add, hg, hg]), smul_add] }
  exact ⟨Nat.card f.ker, u, Nat.card_pos, fun x => same _ _ (hg (f x))⟩

variable {ι P : Type*} [AddCommGroup P]

def complementAddition (B L : AddSubgroup (ι → P)) : (B × L) →+ (ι → P) :=
  B.subtype.comp (AddMonoidHom.fst B L) + L.subtype.comp (AddMonoidHom.snd B L)

/-- §11. Milne, Abelian varieties, Prop. 12.1 supplies a complementary
subvariety. The last clause is the separate morphism descent input for
the addition isogeny. It is needed since maps records base-field rows. -/
def HasComplementIsogeny (B : AddSubgroup (ι → P))
    (maps : AddSubgroup ((ι → P) →+ P)) : Prop :=
  ∃ L : AddSubgroup (ι → P), Function.Surjective (complementAddition B L) ∧
    Finite (complementAddition B L).ker ∧
    ∀ (f : (ι → P) →+ P) (i : ι) (n : ℕ),
      (∀ (a : B) (b : L), f ((a : ι → P) + (b : ι → P)) = n • (a : ι → P) i) →
      f ∈ maps

def HasQuasiProjection (B : AddSubgroup (ι → P))
    (maps : AddSubgroup ((ι → P) →+ P)) : Prop :=
  ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
    (∀ i, (detectorProjection i).comp e ∈ maps) ∧
    (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y)

theorem split_of_isogeny (B : AddSubgroup (ι → P))
    (maps : AddSubgroup ((ι → P) →+ P))
    (h : B ≠ ⊤ → HasComplementIsogeny B maps) :
    B ≠ ⊤ → ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
      (∀ i, (detectorProjection i).comp e ∈ maps) ∧
      (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y) := by
  intro hp
  obtain ⟨L, hs, hf, descent⟩ := h hp
  let _ : Finite (complementAddition B L).ker := hf
  obtain ⟨n, u, hn, hu⟩ := inverse_multiple (complementAddition B L) hs
  have hinv (a : B) (b : L) : u ((a : ι → P) + (b : ι → P)) = n • (a, b) :=
    hu (a, b)
  refine quasiProjection_of_complement B L maps
    (Set.range (fun i => (detectorProjection i).comp B.subtype))
    (fun i => ⟨i, rfl⟩) n hn u hinv ?_
  rintro _ ⟨i, rfl⟩
  apply descent _ i n
  intro a b
  change ((detectorProjection i).comp B.subtype) (u ((a : ι → P) + (b : ι → P))).1 = _
  rw [hinv]
  exact map_nsmul ((detectorProjection i).comp B.subtype) n a

end Q484.Rank

