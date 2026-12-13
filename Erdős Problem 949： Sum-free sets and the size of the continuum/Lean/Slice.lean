import Witness

/-! R001 §2. Ranks on finite coordinate spaces and normalization of a dangerous pair. -/
namespace E949.Ranked

noncomputable section
open scoped Classical

variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]

def nz (x : ι → ℚ) : Finset ι := Finset.univ.filter fun i => x i ≠ 0

def active (U : Set (ι → ℚ)) : Finset ι :=
  Finset.univ.filter fun i => ∃ u ∈ U, u i ≠ 0

@[simp] theorem mem_nz {x : ι → ℚ} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by
  simp [nz]

@[simp] theorem mem_active {U : Set (ι → ℚ)} {i : ι} :
    i ∈ active U ↔ ∃ u ∈ U, u i ≠ 0 := by
  simp [active]

variable (ht : ι → α) (pairRank : ι → ι → α)

def height (x : ι → ℚ) : α := (nz x).sup ht

def rank (D : Finset ι) : α :=
  D.sup ht ⊔ D.sup fun i => D.sup fun k => if i = k then ⊥ else pairRank i k

theorem rank_mono {D E : Finset ι} (h : D ⊆ E) :
    rank ht pairRank D ≤ rank ht pairRank E := by
  unfold rank
  apply sup_le_sup
  · exact Finset.sup_le fun _ hi => Finset.le_sup (f := ht) (h hi)
  · apply Finset.sup_le
    intro i hi
    apply le_trans _ (Finset.le_sup (f := fun j => E.sup fun k =>
      if j = k then ⊥ else pairRank j k) (h hi))
    exact Finset.sup_le fun _ hk =>
      Finset.le_sup (f := fun k => if i = k then ⊥ else pairRank i k) (h hk)

theorem ht_le_rank {D : Finset ι} {i : ι} (hi : i ∈ D) :
    ht i ≤ rank ht pairRank D :=
  (Finset.le_sup (f := ht) hi).trans le_sup_left

def MidRule (S : Set (ι → ℚ)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, rank ht pairRank (nz (v-w)) < height ht v → mid v w ∈ S

variable {U S : Set (ι → ℚ)} {p x y : ι → ℚ} {j : ι} {a b : ℚ}

theorem slice_closed (rule : MidRule ht pairRank S)
    (hj : p j ≠ 0) (small : rank ht pairRank (active U) < ht j) :
    ∀ v ∈ S, ∀ w ∈ S, (∀ i ∉ (↑(active U) : Set ι), v i = p i) →
      (∀ i ∉ (↑(active U) : Set ι), w i = p i) → mid v w ∈ S := by
  intro v hv w hw hvp hwp
  have not_low : j ∉ active U :=
    fun h => (not_le_of_gt small) (ht_le_rank ht pairRank h)
  have high : ht j ≤ height ht v :=
    Finset.le_sup (f := ht) ((mem_nz (x := v) (i := j)).mpr (by rwa [hvp j not_low]))
  have sub : nz (v-w) ⊆ active U := by
    intro i hi
    by_contra h
    exact mem_nz.mp hi (by rw [Pi.sub_apply, hvp i h, hwp i h, sub_self])
  exact rule v hv w hw (lt_of_le_of_lt (rank_mono ht pairRank sub) (small.trans_le high))

/-- Swap the pair and reverse its sign when the second mass is larger. -/
theorem ordered_witness (rule : MidRule ht pairRank S)
    (sym : ∀ v ∈ S, -v ∈ S) (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (hj : p j ≠ 0) (small : rank ht pairRank (active U) < ht j)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ S) (neg : p ∉ S)
    (hx : Mix p U x a) (hy : Mix p U y b) (hd : x - y ∈ S) :
    ∃ d ∈ S, ∃ c : ℚ,
      ((d = x-y ∧ c = a-b) ∨ (d = y-x ∧ c = b-a)) ∧
      0 < c ∧ c < 1 ∧ (∀ i ∉ active U, d i = c * p i) ∧
      (∀ i, (d i = 0 ∧ ∀ u ∈ U, (p+u) i = 0) ↔
        (p i = 0 ∧ ∀ u ∈ U, u i = 0)) := by
  have hz : ∀ i ∉ (↑(active U) : Set ι), ∀ u ∈ U, u i = 0 := by
    intro i hi u h
    by_contra hn
    exact hi (mem_active.mpr ⟨u,h,hn⟩)
  have closed := slice_closed ht pairRank rule hj small
  rcases le_total b a with h | h
  · exact ⟨x-y,hd,a-b,Or.inl ⟨rfl,rfl⟩,witness hx hy h hu hp free neg hd _ hz closed⟩
  · have rev : y - x ∈ S := by simpa only [neg_sub] using sym _ hd
    exact ⟨y-x,rev,b-a,Or.inr ⟨rfl,rfl⟩,witness hy hx h hu hp free neg rev _ hz closed⟩

/-- Restricting a replication history cannot lose a coordinate of the
center or any offset if all test points remain in the retained space. -/
theorem support_restrict (rule : MidRule ht pairRank S)
    (sym : ∀ v ∈ S, -v ∈ S) (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (hj : p j ≠ 0) (small : rank ht pairRank (active U) < ht j)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ S) (neg : p ∉ S)
    (hx : Mix p U x a) (hy : Mix p U y b) (hd : x - y ∈ S)
    (keep : Set ι) (diff : ∀ i ∉ keep, (x-y) i = 0)
    (test : ∀ i ∉ keep, ∀ u ∈ U, (p+u) i = 0) :
    j ∈ keep ∧ ∀ i ∉ keep, p i = 0 ∧ ∀ u ∈ U, u i = 0 := by
  obtain ⟨d,_,c,orient,_,_,_,he⟩ :=
    ordered_witness ht pairRank rule sym free hj small hu hp neg hx hy hd
  have all : ∀ i ∉ keep, p i = 0 ∧ ∀ u ∈ U, u i = 0 := by
    intro i hi
    refine (he i).mp ⟨?_,test i hi⟩
    rcases orient with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact diff i hi
    · rw [← neg_sub x y, Pi.neg_apply, diff i hi, neg_zero]
  exact ⟨by by_contra h; exact hj (all j h).1,all⟩

#print axioms slice_closed
#print axioms ordered_witness
#print axioms support_restrict
end
end E949.Ranked

