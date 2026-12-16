import Q484.Spectral.LatticeSupport

namespace Q484.Spectral
noncomputable section
open scoped Classical

structure FixedPorts (r R : ℕ) where
  m : ℕ
  [positive : NeZero m]
  sites : Finset (Fin r)
  cell : Fin (R^3) → (Fin r → ℕ) → Fin r → Equiv.Perm (ZMod m)
  check : Fin (R^3) → (Fin r → ℕ) → Fin r → Equiv.Perm (ZMod m)

attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {A : Type*} (P : A → FixedPorts r R)

structure PortChoice (g : Fin r → ℝ) where
  star : A → Fin r
  mem : ∀ a, star a ∈ (P a).sites
  largest : ∀ a j, j ∈ (P a).sites → j ≠ star a → g j < g (star a)

variable {g h : Fin r → ℝ} (c : PortChoice P g)

abbrev chamberPorts (a : A) : LatticePorts r R g where
  m := (P a).m
  positive := (P a).positive
  sites := (P a).sites
  star := c.star a
  mem := c.mem a
  largest := c.largest a
  outCell k y := (P a).cell k y.val (c.star a)
  outCheck k y := (P a).check k y.val (c.star a)
  inCell k y j := (P a).cell k y.val j.val
  inCheck k y j := (P a).check k y.val j.val

abbrev PortSymbols := ∀ a : A, Fin (R^3) → (Fin r → ℕ) → Fin r → ZMod (P a).m

variable (F : PortSymbols P)

def chamberInput : latticeInputs (chamberPorts P c) :=
  fun a k j y => F a k y.val j.val

def chamberWord : latticeWords (chamberPorts P c) :=
  fun a k y => F a k y.val (c.star a)

def portsCopy : Prop :=
  ∀ a k (o : Fin r → Fin R) i, i ∈ (P a).sites → ∀ j, j ∈ (P a).sites →
    F a k (checkAt i o) i = F a k (checkAt j o) j

theorem chamberSource_eq (hc : portsCopy P F) (a : A) (k : Fin (R^3))
    (y : ↥(reachedChecks R (P a).sites)) (j : ↥((P a).sites.erase (c.star a))) :
    (latticeSource (P a).m g (c.mem a) (c.largest a) (chamberInput P c F a k) y j).elim
      id (fun z => chamberWord P c F a k z.val) = F a k y.val j.val := by
  unfold latticeSource
  split
  · rename_i hy
    have hex : ∃ o : Fin r → Fin R, checkAt j.val o = y.val := by
      obtain ⟨o, _, ho⟩ := Finset.mem_image.mp hy
      exact ⟨o, ho⟩
    have he := hc a k (Classical.choose hex) (c.star a) (c.mem a) j.val
      (Finset.mem_erase.mp j.property).2
    rw [Classical.choose_spec hex] at he
    exact he
  · rfl

def fixedValid : Prop :=
  ∀ a k (y : ↥(reachedChecks R (P a).sites)),
    (∑ j ∈ (P a).sites, (P a).check k y.val j ((P a).cell k y.val j (F a k y.val j))) = 0

theorem chamberValid_iff (hc : portsCopy P F) :
    latticeValid (chamberPorts P c) (chamberInput P c F) (chamberWord P c F) ↔
      fixedValid P F := by
  unfold latticeValid fixedValid
  refine forall_congr' fun a => forall_congr' fun k => forall_congr' fun y => ?_
  let f := fun j => (P a).check k y.val j ((P a).cell k y.val j (F a k y.val j))
  change _ ↔ (∑ j ∈ (P a).sites, f j) = 0
  rw [← Finset.add_sum_erase _ f (c.mem a)]
  apply iff_of_eq
  apply congrArg (fun t : ZMod (P a).m => t = 0)
  apply congrArg (fun t => f (c.star a) + t)
  rw [← Finset.sum_attach ((P a).sites.erase (c.star a)) f]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t => (P a).check k y.val j.val ((P a).cell k y.val j.val t))
    (chamberSource_eq P c F hc a k y j)

theorem chamberValid_change (d : PortChoice P h) (hc : portsCopy P F) :
    latticeValid (chamberPorts P c) (chamberInput P c F) (chamberWord P c F) ↔
      latticeValid (chamberPorts P d) (chamberInput P d F) (chamberWord P d F) :=
  (chamberValid_iff P c F hc).trans (chamberValid_iff P d F hc).symm

def chamberOutput : latticeOutputs (chamberPorts P c) :=
  fun a k y => F a k y.val (c.star a)

def sameBoundary (G : PortSymbols P) : Prop :=
  ∀ a k j, j ∈ (P a).sites → ∀ y ∈ freeChecks R (P a).sites j, G a k y j = F a k y j

def starCheck (a : A) (o : Fin r → Fin R) :
    ↥(reachedChecks R (chamberPorts P c a).sites) :=
  ⟨checkAt (c.star a) o, Finset.mem_biUnion.mpr
    ⟨_, c.mem a, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩⟩

def liftWord (w : latticeWords (chamberPorts P c)) : PortSymbols P :=
  fun a k y j =>
    if he : ∃ o : Fin r → Fin R, checkAt j o = y then
      w a k (starCheck P c a (Classical.choose he))
    else F a k y j

theorem liftWord_boundary (w : latticeWords (chamberPorts P c)) :
    sameBoundary P F (liftWord P c F w) := by
  intro a k j _ y hy
  unfold liftWord
  split
  · rename_i he
    obtain ⟨o, ho⟩ := he
    exact ((Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, ho⟩)).elim
  · rfl

theorem liftWord_cell (w : latticeWords (chamberPorts P c)) (a : A) (k : Fin (R^3))
    (o : Fin r → Fin R) (j : Fin r) :
    liftWord P c F w a k (checkAt j o) j =
      w a k (starCheck P c a o) := by
  have he : ∃ p : Fin r → Fin R, checkAt j p = checkAt j o := ⟨o,rfl⟩
  unfold liftWord
  rw [dite_eq_left he]
  apply congrArg (w a k)
  apply congrArg (starCheck P c a)
  funext l
  exact Fin.ext (Nat.add_right_cancel (congrFun (Classical.choose_spec he) l))

theorem liftWord_copy (w : latticeWords (chamberPorts P c)) :
    portsCopy P (liftWord P c F w) := by
  intro a k o i _ j _
  rw [liftWord_cell, liftWord_cell]

theorem liftWord_word (w : latticeWords (chamberPorts P c))
    (hw : latticeOutput (chamberPorts P c) (chamberInput P c F) w = chamberOutput P c F) :
    chamberWord P c (liftWord P c F w) = w := by
  funext a k y
  change liftWord P c F w a k y.val (c.star a) = w a k y
  by_cases hy : y.val ∈ suppliedChecks R (c.star a)
  · obtain ⟨o, _, ho⟩ := Finset.mem_image.mp hy
    rw [← ho, liftWord_cell]
    exact congrArg (w a k) (Subtype.ext ho)
  · have hm : y.val ∈ freeChecks R (P a).sites (c.star a) :=
      Finset.mem_sdiff.mpr ⟨y.property, hy⟩
    rw [liftWord_boundary P c F w a k _ (c.mem a) _ hm]
    exact (congrFun (congrFun (congrFun hw a) k) ⟨y.val, hm⟩).symm

theorem chamberInput_eq {G : PortSymbols P} (hb : sameBoundary P F G) :
    chamberInput P c G = chamberInput P c F := by
  funext a k j y
  exact hb a k j.val (Finset.mem_erase.mp j.property).2 y.val y.property

variable [Fintype A] {L : Type*} [Fintype L]

theorem chamberSupport_iff
    (sign : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) → L → Bool) :
    sweepCoefficient (latticeValid (chamberPorts P c)) (latticeOutput (chamberPorts P c))
      sign (chamberInput P c F) (chamberOutput P c F) ≠ 0 ↔
    ∃ G, sameBoundary P F G ∧ portsCopy P G ∧ fixedValid P G := by
  constructor
  · intro hs
    obtain ⟨w, hw, _⟩ := latticeWords_unique (chamberPorts P c) (chamberInput P c F)
    have ho := (sweepCoefficient_ne_zero _ _ sign (latticeWords_unique (chamberPorts P c))
      _ w hw (chamberOutput P c F)).mp hs
    have hb := liftWord_boundary P c F w
    have hc := liftWord_copy P c F w
    refine ⟨_, hb, hc, (chamberValid_iff P c _ hc).mp ?_⟩
    rw [chamberInput_eq P c F hb, liftWord_word P c F w ho]
    exact hw
  · rintro ⟨G, hb, hc, hv⟩
    have hw := (chamberValid_iff P c G hc).mpr hv
    rw [chamberInput_eq P c F hb] at hw
    apply (sweepCoefficient_ne_zero _ _ sign (latticeWords_unique (chamberPorts P c))
      _ _ hw (chamberOutput P c F)).mpr
    funext a k y
    exact hb a k _ (c.mem a) y.val y.property

end
end Q484.Spectral
