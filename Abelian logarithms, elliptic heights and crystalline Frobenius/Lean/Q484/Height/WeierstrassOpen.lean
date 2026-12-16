import Q484.Height.WeierstrassAdele

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine

variable {I A : Type} [AddCommGroup A] [TopologicalSpace A]

/-- An open subgroup contains all towers supported at one prime,
up to finitely many exceptional primes. No compactness is needed. -/
theorem adelic_open_single (H : AddSubgroup (adelicTate I A))
    (ho : IsOpen (H : Set (adelicTate I A))) :
    ∀ᶠ l : Nat.Primes in cofinite, ∀ x : adelicTate I A,
      (∀ r, r ≠ l → x.val r = 0) → x ∈ H := by
  classical
  let bad (l : Nat.Primes) (x : adelicTate I A) :=
    (∀ r, r ≠ l → x.val r = 0) ∧ x ∉ H
  have pick : ∀ l, ∃ x : adelicTate I A, (∀ r, r ≠ l → x.val r = 0) ∧
      ((∃ y, bad l y) → x ∉ H) := by
    intro l
    by_cases h : ∃ y, bad l y
    · obtain ⟨y,hy,hn⟩ := h
      exact ⟨y,hy,fun _ => hn⟩
    · exact ⟨0,fun _ _ => rfl,fun he => (h he).elim⟩
  choose x hx hn using pick
  have ht : Tendsto x cofinite (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro r
    apply tendsto_const_nhds.congr'
    have hr : ∀ᶠ l in cofinite, l ≠ r := by
      change {l : Nat.Primes | ¬ l ≠ r}.Finite
      simpa using Set.finite_singleton r
    filter_upwards [hr] with l hl
    exact (hx l r (Ne.symm hl)).symm
  filter_upwards [ht.eventually (ho.mem_nhds H.zero_mem)] with l hl
  intro y hy
  by_contra hne
  exact hn l ⟨y,hy,hne⟩ hl

theorem adelic_open_project (H : AddSubgroup (adelicTate I A))
    (ho : IsOpen (H : Set (adelicTate I A))) :
    ∀ᶠ l : Nat.Primes in cofinite, ∀ x : adelicTate I A,
      ∃ y : H, y.val.val l = x.val l := by
  classical
  filter_upwards [adelic_open_single H ho] with l hl
  intro x
  let y : Nat.Primes → ℕ → I → A := fun r => if r = l then x.val r else 0
  have hy : y ∈ adelicTate I A := by
    intro r i
    by_cases hr : r = l
    · simpa only [y, if_pos hr] using x.property r i
    · simp [y, hr]
  exact ⟨⟨⟨y,hy⟩,hl ⟨y,hy⟩ (fun r hr => if_neg hr)⟩, if_pos rfl⟩

variable {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type) [Field L] [Algebra K L] [DecidableEq L] [DecidableEq K]
  (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
  (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
  (step : ∀ l n i, l.val • q l (n+1) i = q l n i)

/-- Bertrand, Theorem 5.2, is used only for openness in the product
topology, with the geometric point group given the discrete topology. -/
theorem weierstrassKummer_of_open
    (ho : letI : TopologicalSpace (Point (E.baseChange L)) := ⊥
          IsOpen ((adelicKummerMap E L P q hq step).range :
            Set (adelicTate I (Point (E.baseChange L))))) :
    ∀ᶠ l : Nat.Primes in cofinite,
      ∀ basis : killedBy l.val (Point (E.baseChange L)) ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (fun a : Point (E.baseChange L) => l.val • a) →
      Function.Surjective (weierstrassKummer E L l.val basis P (q l 0) (hq l)) := by
  letI : TopologicalSpace (Point (E.baseChange L)) := ⊥
  filter_upwards [adelic_open_project (adelicKummerMap E L P q hq step).range ho] with l hl
  intro basis div u
  obtain ⟨x,hx⟩ := adeleProjection_surjective l basis div u
  obtain ⟨⟨y,g,rfl⟩,hy⟩ := hl x
  have hg : g.toMul.val ∈ weierstrassKernel E L l.val := by
    simpa only [Nat.sub_add_cancel l.property.pos] using
      (Subgroup.mem_iInf.mp g.toMul.property (l.val - 1))
  refine ⟨⟨g.toMul.val,hg⟩, ?_⟩
  rw [← hx]
  funext i
  apply congrArg basis
  apply Subtype.ext
  exact congrFun (congrFun hy 0) i

end Q484.Height
