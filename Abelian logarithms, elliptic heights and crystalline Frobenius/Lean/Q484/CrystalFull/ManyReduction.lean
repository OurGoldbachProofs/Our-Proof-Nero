import Q484.CrystalFull.ManySelected
import Q484.CrystalFull.ManyRows
import Q484.Scales.Negligible
import Q484.Height.PoolCofinite
namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Height
open Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem tate_reduction_selected {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (tests : Finset (Fin 5 → ℤ)) {good : Nat.Primes → Prop} (hg : ∀ᶠ l in cofinite, good l) (hd : d = Fintype.card (Words ι m))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (A : ℝ) :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) ((Words ι m) → ZMod l.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      , (∀ᶠ r in atTop, letI := poolFintype betti m (P r); ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
          ((univ.filter (fun g : (poolGalois betti m (P r)).range =>
            complementEvent (W r) (B r) (h r) (poolAction betti m (P r))
              (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
            (univ : Finset (poolGalois betti m (P r)).range).card ≤
              A * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, Nonempty (ReductionWindow betti good m (equationSpace ℂ (F r)) tests) := by
  intro F W B _ h upper
  let t := (testMass ι m tests).natAbs
  have ht : testMass ι m tests ≤ (2 : ℤ)^t := by
    apply (le_abs_self _).trans
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have hu := tate_stable_selected (K := K) sel (t+2*d*d+1) (1+2*d)
    hd hδ hδ1 hp hb a ha betti A B h upper
  have hw := window_top_stages hb (sel.mono fun _ hr => hr.stage)
  have hgood := pool_cofinite P _ hw (by
    filter_upwards [hp] with r hr
    exact fun _ hl => (primeWindow_mem (hr.1 hl)).1.le) hg
  filter_upwards [hu,hgood,sel] with r hr hgr hs
  obtain ⟨S,sub,many,stable⟩ := hr
  let l := prevBits b r (j r)
  refine reduction_from_rows betti (F r) l d (t+(l+((d+l)*d+1)))
    (by rw [← hd]; exact (Nat.lt_two_pow_self (n := d)).le) ?_ tests good S
    (fun p hmem => (inst r ⟨p,sub hmem⟩).out)
    (fun p hmem => hgr ⟨p,sub hmem⟩) ?_ ?_ ?_
  · intro f hf i
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs.rows f hf i
  · intro p hmem g y hy
    obtain ⟨u,hu'⟩ := poolAction_agree betti m (P r) g
    have he := hu' ⟨p,sub hmem⟩ y
    exact he.symm ▸ stable ⟨p,sub hmem⟩ hmem u y hy
  · rw [← hd, pow_add (2 : ℤ) t, pow_add (2 : ℤ) l]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  · rw [← hd, show (d+l)*d+(t+(l+((d+l)*d+1))) = t+2*d*d+1+(1+2*d)*l by ring]
    exact many

end Q484.CrystalFull
