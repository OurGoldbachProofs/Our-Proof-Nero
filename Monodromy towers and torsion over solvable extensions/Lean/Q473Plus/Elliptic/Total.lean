import Q473Plus.TowerLog
namespace Q473Plus.Elliptic
open Filter Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

def Two (f : ℕ → ℝ) : Prop :=
  ∃ (s : ℝ) (b : ℕ → ℝ), Function.Periodic b 2 ∧
    ∀ᶠ h in atTop, f h = s * 2^h + b h

theorem sumTwo {P : Type*} [Fintype P] (f : P → ℕ → ℝ)
    (hf : ∀ p, Two (f p)) : Two (fun n => ∑ p, f p n) := by
  classical
  unfold Two at *
  choose s b per law using hf
  refine ⟨∑ p, s p, fun n => ∑ p, b p n, ?_, ?_⟩
  · intro n
    exact Finset.sum_congr rfl (fun i _ => per i n)
  · filter_upwards [eventually_all.mpr law] with n hn
    simp only [hn, Finset.sum_add_distrib, Finset.sum_mul]

theorem cyclicTwo {p : ℕ} (hp : p.Prime) {e : ℕ → ℕ} {r : ℚ} 
     (b : ℕ → ℚ) (per : Function.Periodic b 2)
    (law : ∀ᶠ h in atTop, (e h : ℚ) = r * 2^h + b h) :
    Two (fun h => Real.log (Nat.card (ZMod (p ^ e h)))) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨r * Real.log p,fun h => (b h : ℝ) * Real.log p,
    fun h => by simp only [per h],?_⟩
  filter_upwards [law] with h he
  have eq : (e h : ℝ) = (r : ℝ) * 2^h + b h := by exact_mod_cast he
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, eq]
  ring



theorem twoCongr {f g : ℕ → ℝ} (hf : Two f) (eq : ∀ᶠ h in atTop, g h = f h) :
    Two g := by
  obtain ⟨s,b,hb,h⟩ := hf
  refine ⟨s,b,hb,?_⟩
  filter_upwards [eq,h] with n e a
  exact e.trans a

theorem primaryTwo {p : ℕ} (hp : p.Prime) {N : Type} [Fintype N]
    {X : ℕ → Type*} [∀ h, AddCommGroup (X h)]
    (a : ℕ → N → ℕ) (r : N → ℚ) (b : N → ℕ → ℚ)
    (per : ∀ j, Function.Periodic (b j) 2)
    (law : ∀ᶠ h in atTop, Nonempty (X h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a h j : ℚ) = r j * 2^h + b j h) :
    Two (fun h => Real.log (Nat.card (X h))) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply twoCongr (sumTwo (fun j h => Real.log (Nat.card (ZMod (p ^ a h j))))
    (fun j => cyclicTwo hp (r := r j) (b j) (per j) (law.mono (fun _ he => he.2 j))))
  filter_upwards [law] with n hn
  obtain ⟨e⟩ := hn.1
  rw [Nat.card_congr e.toEquiv]
  exact log_card_pi _

theorem totalTwo (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion A, p • x = 0 → x = 0)
    [∀ h, Finite (torsionOver A (solvableLayer K h))]
    (law : ∀ p ∈ S, Two (fun h => Real.log (Nat.card (PrimaryTower A p h)))) :
    Two (fun h => Real.log (Nat.card (torsionOver A (solvableLayer K h)))) := by
  classical
  let val : ↥S → ℕ := Subtype.val
  have tor : ∀ x : SolTorsion A, 0 < addOrderOf x := by
    intro x
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have supp : ∀ p : ℕ, p.Prime → (∃ y : SolTorsion A, p • y = 0 ∧ y ≠ 0) → ∃ i, val i = p := by
    rintro p h ⟨x,hx,hne⟩
    exact ⟨⟨p,Classical.byContradiction fun hn => hne (support p h hn x hx)⟩,rfl⟩
  let e := decompose val (fun p => hp p p.property) Subtype.val_injective tor supp (layers A)
  apply twoCongr (sumTwo (fun p : ↥S => fun h => Real.log (Nat.card (PrimaryTower A p.val h)))
    (fun p => law p p.property))
  apply Eventually.of_forall
  intro h
  letI : ∀ p : ↥S, Finite (PrimaryTower A p.val h) := fun p => primaryFinite A p.val h
  let t := ((layerEquiv A h).symm.toEquiv.trans (e.restrict h).toEquiv).trans
    (layerProduct (primaryLayers val (layers A)) h)
  rw [Nat.card_congr t]
  exact log_card_pi (fun p : ↥S => ↥(PrimaryTower A p.val h))

end Q473Plus.Elliptic

