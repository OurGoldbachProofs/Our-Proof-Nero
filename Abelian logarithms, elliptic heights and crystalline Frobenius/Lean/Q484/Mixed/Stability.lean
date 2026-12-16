import Q484.Mixed.Selected
import Q484.Mixed.StableWindow
namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

open scoped Classical
open Finset

theorem stable_mixed_galois
    {c : ℕ} (hc : 0 < c) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (σ : L →+* ℂ) (cd : SchemeRemond E T R c L)
    {m p B d : ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ} {v : I ⊕ T → ℂ}
    {j q : ℕ → ℕ} (hB : 0 < B)
    (hs : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r))
    (F : ℕ → Type) [∀ r, Field (F r)] [∀ r, Algebra K (F r)]
    [∀ r, Algebra (F r) L] [∀ r, IsScalarTower K (F r) L]
    [∀ r, Normal K (F r)] [∀ r, Fintype (F r ≃ₐ[K] F r)]
    (Q : ∀ r, vectorPoints E T (F r))
    (hdim : d = Fintype.card (Fin m → Letter (I ⊕ T)))
    {δ : ℝ} (hδ : 1 / (B : ℝ) ≤ δ) (D : ℝ) :
    let H := fun r => stageSystem m τ U v d (level B d) (cutoff B) r (j r)
    let P := fun r => primeWindowSet (window B r (j r))
    let N := fun r => (sampledIndex (H r) (P r) (q r)) ^ m
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (H r)
    ∀ (S : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (I ⊕ T) m → ZMod l.val))
      [∀ r, ∀ l : ↥(P r), Fintype (S r l →ₗ[ZMod l.val] W r l)]
      (hS : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (S r l)),
    (∀ᶠ r in atTop, N r • Q r = vectorMarked E T R ∧
      (∀ z, N r • z = 0 → ∃ x, kE x = z) ∧
      (∀ y, N r • y = 0 → ∃ x, towerPoints K (F r) L E.total x = y) ∧
      (∀ z : Lˣ, z ^ N r = 1 → ∃ u : (F r)ˣ,
        Units.map (algebraMap (F r) L).toMonoidHom u = z)) →
    (∀ᶠ r in atTop, ∀ [NeZero (N r)],
      letI := vectorAction E T (F r)
      ∀ (label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r)),
      (∀ w, vectorEmbedding E T kE σ (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) →
      ∀ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r)
        (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), S r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : F r ≃ₐ[K] F r =>
          complementEvent (W r) (S r) (hS r)
            (fun l => galOrdered (hd l) label hi ho (Q r) hf m)
            (Q484.Scales.count B r (j r)) g z)).card : ℝ) /
          (univ : Finset (F r ≃ₐ[K] F r)).card ≤ D * (degree B r (j r) : ℝ)^(-δ)) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (H r), ∀ x : I ⊕ T → ℂ,
        tensorShear m x z ∈ equationSpace ℂ (H r) := by
  intro H P N W S _ hS data upper
  have available := selected_mixed_galois E T I hc R dense tors powers a b hb hind k hk
    units expE onto ker kE kinjE σ cd hB hs F Q
  apply stable_window m τ U v hdim (hs.mono fun _ h => h.stage) hB hδ D
    (G := fun r => F r ≃ₐ[K] F r) S hS
  filter_upwards [available, data, upper] with r hr hdata hu
  letI : NeZero (N r) := ⟨hr.1.ne'⟩
  letI := vectorAction E T (F r)
  obtain ⟨hq, he, ht, hμ⟩ := hdata
  obtain ⟨label, hp, hi, ho, hf, hd, orbit⟩ := hr.2 hq he ht hμ
  exact ⟨fun l => galOrdered (hd l) label hi ho (Q r) hf m,
    orbit, hu label hp hi ho hf hd⟩

end Q484.Mixed
