import Q484.Local.GroupRankFinite
import Q484.Local.GroupRankPaper

namespace Q484.Local
open NumberField

variable {F G D S : Type} [Field F] [NumberField F] [Fintype G] [Fintype D]
  {t : G → ℕ}

theorem groupRankFiniteRange
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hrow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H) :
    Finite (Set.range raw) := by
  classical
  let A := fun g (i : Fin (t g)) => {z : F | ∃ u k r, raw u g (i,k) (i,r) = z}
  letI : ∀ g i, Fintype ↥(A g i) := fun g i => (hrow g i).finite.fintype
  let encode : Set.range raw → ∀ g i, D → D → ↥(A g i) :=
    fun x g i k r => ⟨x.val g (i,k) (i,r), by
      obtain ⟨u,hu⟩ := x.property
      exact ⟨u,k,r,by rw [hu]⟩⟩
  apply Finite.of_injective encode
  rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ he
  apply Subtype.ext
  funext g
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,r⟩
  change raw u g (i,k) (j,r) = raw v g (i,k) (j,r)
  by_cases h : i = j
  · subst j
    exact congrArg Subtype.val (congrFun (congrFun (congrFun (congrFun he g) i) k) r)
  · rw [block g u _ _ h, block g v _ _ h]

private theorem groupRank_const (x : F) (d : Empty →₀ ℕ) :
    (MvPolynomial.C x : MvPolynomial Empty F).coeff d = x := by
  have hd : d = 0 := by ext i; exact i.elim
  simp [hd]

set_option maxHeartbeats 2400000 in
theorem groupRankScalar {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (hb : ∀ l, 0 ≤ b l) (ha : ∀ l, 0 ≤ a l)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      l (raw u g (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ (l : FinitePlace F) (u : S) i j,
        l ((sumGrid idx (raw u) * sumGrid idx C) i j) ≤
          max (l ((2 : F) ^ groupRankBits F T H))⁻¹
            ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j,
        ‖l.embedding ((sumGrid idx (raw u) * sumGrid idx C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  classical
  letI := groupRankFiniteRange raw block H hrow
  letI := Fintype.ofFinite (Set.range raw)
  let P := fun (x : Set.range raw) g =>
    (x.val g).map (MvPolynomial.C : F →+* MvPolynomial Empty F)
  have pblock : ∀ g x (i j : Fin (t g) × D), i.1 ≠ j.1 → P x g i j = 0 := by
    rintro g ⟨_,u,rfl⟩ i j h
    simp [P,block g u i j h]
  have prow : ∀ g i, jointEnvelope (K := F)
      (fun z => ∃ x k r d, (P x g (i,k) (i,r)).coeff d = z) H := by
    intro g i
    have eq : (fun z => ∃ x k r d, (P x g (i,k) (i,r)).coeff d = z) =
        (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) := by
      funext z
      apply propext
      constructor
      · rintro ⟨⟨_,u,rfl⟩,k,r,d,h⟩
        exact ⟨u,k,r,by simpa only [P,Matrix.map_apply,groupRank_const] using h⟩
      · rintro ⟨u,k,r,rfl⟩
        exact ⟨⟨raw u,u,rfl⟩,k,r,0,groupRank_const _ _⟩
    rw [eq]
    exact hrow g i
  have pfin : ∀ g (l : FinitePlace F) x d i, i ∉ bad g l → ∀ k r,
      l ((P x g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l := by
    rintro g l ⟨_,u,rfl⟩ d i hi k r
    simpa only [P,Matrix.map_apply,groupRank_const] using reg g l u i hi k r
  have pinf : ∀ g (l : InfinitePlace F) x d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((P x g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ a l := by
    rintro g l ⟨_,u,rfl⟩ d i hi k r
    simpa only [P,Matrix.map_apply,groupRank_const] using reg' g l u i hi k r
  obtain ⟨C,hr,htot,hf,hi⟩ := groupRankPaper fw t T c hT ht idx P pblock H hh prow
    b a hb ha bad bad' hc hc' pfin pinf
  have eq (u : S) : (sumGrid idx (P ⟨raw u,u,rfl⟩)).map (fun q => q.coeff 0) =
      sumGrid idx (raw u) := by
    rw [sumGrid_coeff]
    apply congrArg (sumGrid idx)
    funext g
    apply Matrix.ext
    intro i j
    exact groupRank_const _ _
  refine ⟨C,hr,htot,?_,?_⟩
  · intro l u i j
    rw [← eq u]
    exact hf l _ i j 0
  · intro l u i j
    rw [← eq u]
    exact hi l _ i j 0

end Q484.Local
