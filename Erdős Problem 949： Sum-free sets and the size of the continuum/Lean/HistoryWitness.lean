import Slice
import HistoryLocation

namespace E949.History
open E949.Ranked
noncomputable section
open scoped Classical

variable {ι α σ : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {U S : Set (ι → ℚ)} {p x y : ι → ℚ} {j : ι} {a b : ℚ}

def tests (p : ι → ℚ) (U : Set (ι → ℚ)) (d : ι → ℚ) : Set (ι → ℚ) :=
  {t | t = d ∨ ∃ u ∈ U, t = p+u}

def clique (edge : ι → ι → Prop) (t : ι → ℚ) : Prop :=
  ∀ i k, t i ≠ 0 → t k ≠ 0 → edge i k

variable (ht : ι → α) (pairRank : ι → ι → α)

def low (i k j : ι) : Prop := rank ht pairRank {i,k} < ht j

/-- This directly applies the graph and location arguments to the original
    tests, without imposing an orientation on the two dyadic expressions. -/
theorem witness_graph
    (rule : MidRule ht pairRank S)
    (sym : ∀ v ∈ S, -v ∈ S) (free : ∀ v ∈ S, ∀ w ∈ S, v + w ∉ S)
    (hj : p j ≠ 0) (small : rank ht pairRank (active U) < ht j)
    (hu : U.Nonempty) (hp : ∀ v ∈ U, p + v ∈ S) (neg : p ∉ S)
    (hx : Mix p U x a) (hy : Mix p U y b) (hd : x - y ∈ S)
    {edge : ι → ι → Prop} {source : ι → σ} {allowed : σ → σ → σ → Prop}
    (threshold : Threshold edge (low ht pairRank) source allowed)
    (allCliques : ∀ v ∈ S, clique edge v) :
    clique edge p ∧
    (∀ kind : σ → Option Bool,
      (∀ u v k, allowed u v k → kind k = none → together (kind u) (kind v)) →
      (∀ t ∈ tests p U (x-y), clique (fun i k => together (kind (source i)) (kind (source k))) t) →
      clique (fun i k => together (kind (source i)) (kind (source k))) p) ∧
    (∀ side : ι → Option Bool,
      (side j = none → ∀ i k, low ht pairRank i k j → together (side i) (side k)) →
      (∀ t ∈ tests p U (x-y), clique (fun i k => together (side i) (side k)) t) →
      ∃ branch : Bool, ∀ t ∈ tests p U (x-y), ∀ i, t i ≠ 0 → together (side i) (some branch)) := by
  obtain ⟨d,_,c,orient,hc,_,out,eq⟩ :=
    ordered_witness ht pairRank rule sym free hj small hu hp neg hx hy hd
  have diff : ∀ i, (x-y) i = 0 ↔ d i = 0 := by
    intro i
    rcases orient with ⟨e,_⟩|⟨e,_⟩
    · rw [e]
    · rw [e, ← neg_sub x y, Pi.neg_apply, neg_eq_zero]
  have outside : ∀ i ∉ active U, ∀ t ∈ tests p U (x-y), t i ≠ 0 ↔ p i ≠ 0 := by
    intro i hi t ht'
    rcases ht' with rfl | ⟨u,hu',rfl⟩
    · rw [ne_eq, diff i, out i hi, mul_eq_zero, or_iff_right hc.ne']
    · have zu : u i = 0 := by
        by_contra hn
        exact hi (mem_active.mpr ⟨u,hu',hn⟩)
      rw [Pi.add_apply,zu,add_zero]
  have onJ : ∀ t ∈ tests p U (x-y), t j ≠ 0 := by
    have hj' : j ∉ active U := fun hj' => small.not_ge (ht_le_rank ht pairRank hj')
    exact fun t h => (outside j hj' t h).mpr hj
  have cover : ∀ i, p i ≠ 0 → ∃ t ∈ tests p U (x-y), t i ≠ 0 := by
    intro i hi
    by_contra! no
    have hz := no (x-y) (Or.inl rfl)
    exact hi ((eq i).mp ⟨(diff i).mp hz, fun u h => no (p+u) (Or.inr ⟨u,h,rfl⟩)⟩).1
  have bound : ∀ i ∈ (↑(active U) : Set ι), ∀ k ∈ (↑(active U) : Set ι), low ht pairRank i k j := by
    intro i hi k hk
    apply lt_of_le_of_lt _ small
    apply rank_mono
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hi
    · exact hk
  have common : ∀ i, p i ≠ 0 → i ∉ (↑(active U) : Set ι) →
      ∀ t ∈ tests p U (x-y), t i ≠ 0 :=
    fun i h hi t ht' => (outside i hi t ht').mpr h
  have ct : ∀ t ∈ tests p U (x-y), clique edge t := by
    rintro t (rfl|⟨u,h,rfl⟩)
    · exact allCliques _ hd
    · exact allCliques _ (hp u h)
  refine ⟨centre_clique threshold p _ j _ onJ cover common bound ct, ?_, ?_⟩
  · intro kind forbid pureT
    exact centre_pure threshold kind forbid p _ j _ onJ cover common bound ct pureT
  · intro side cross old
    exact old_tests side j (↑(active U)) _ onJ
      (fun i hi t h hn v hv => (outside i hi v hv).mpr ((outside i hi t h).mp hn))
      (fun root i hi k hk => cross root i k (bound i hi k hk)) old

#print axioms witness_graph
end
end E949.History
