import HistoryGroup
import HistoryAligned

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked
open scoped Classical

variable {ι α I : Type} [LinearOrder α] [OrderBot α]
    {K : Data ι α} {P Q : Piece ι} {J : Set ι} {R : Finset ι}
    {x y : ι → ℚ} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

theorem RootDanger.transfer (d : RootDanger K Q y J R)
    (m : Mirror K P Q f send) (p : Valid K P)
    (sub : (↑R : Set ι) ⊆ J) (common : P.coords ∩ Q.coords = J)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y) :
    RootDanger K P x J R := by
  obtain ⟨j,U,priv,danger,supp⟩ := d
  obtain ⟨i,eq,_,_,small⟩ := m.ext.pull_danger p.2.2.initial danger
  have cp : pull f (pull Subtype.val y) = pull Subtype.val x := by
    rw [← correspond]
    exact m.ext.labels.retract _
  refine ⟨i,pull f '' U,?_,?_,?_⟩
  · intro h
    have mem : i.val ∈ Q.coords := (show i.val ∈ P.coords ∩ Q.coords by rwa [common]).2
    have same : j.val = i.val := by rw [← eq]; exact m.fixed i mem
    exact priv (same.symm ▸ h)
  · rw [← cp]
    exact small
  · rintro _ ⟨u,hu,rfl⟩ a ha
    have h := supp u hu (f a) ha
    have both : (f a).val ∈ P.coords ∩ Q.coords := by rw [common]; exact sub h
    rwa [← m.back a both.1]

variable {family : I → Piece ι} {candidate : I → ι → ℚ} {δ : α}

structure Group (K : Data ι α) (family : I → Piece ι) (candidate : I → ι → ℚ)
    (J : Set ι) (R : Finset ι) (δ : α) : Prop where
  valid : ∀ i, Valid K (family i)
  support : ∀ i, Supported (family i).coords (candidate i)
  finite : J.Finite
  delta : ∀ i j, i ≠ j → (family i).coords ∩ (family j).coords = J
  count : (Set.Iic δ).Countable
  bound : ∀ i, ∀ k ∈ (family i).coords, K.ht k ≤ δ
  high : ∀ i, ∀ k ∈ (family i).coords \ J, rank K.ht K.pair R < K.ht k

def NoHit (K : Data ι α) (family : I → Piece ι) (candidate : I → ι → ℚ) : Prop :=
  ∀ i j, i ≠ j → ∀ T, Valid K T → Extends T (family i) → Extends T (family j) →
    candidate i + candidate j ∉ T.spectrum

theorem Group.hit (g : Group K family candidate J R δ)
    (strong : Strong K) (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (large : ¬ Countable I)
    (allDanger : ∀ i, RootDanger K (family i) (candidate i) J R) :
    ∃ i j, i ≠ j ∧ ∃ T, Valid K T ∧ Extends T (family i) ∧ Extends T (family j) ∧
      candidate i + candidate j ∈ T.spectrum := by
  obtain ⟨i,j,ne,clear,tall,_,_,m,same,co⟩ := aligned_pair strong small large g.valid
    g.finite g.delta g.count g.bound (fun i => (allDanger i).leaf) candidate
  exact ⟨i,j,ne,(allDanger i).hit m (g.valid i) (g.valid j) (g.delta i j ne)
    clear tall same (g.support i) (g.support j) co (g.high i)⟩

theorem Group.countable_danger (g : Group K family candidate J R δ)
    (strong : Strong K) (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (nohit : NoHit K family candidate) :
    {i | RootDanger K (family i) (candidate i) J R}.Countable := by
  let A := {i | RootDanger K (family i) (candidate i) J R}
  by_contra big
  have large : ¬ Countable ↥A := fun h => big (Set.countable_coe_iff.mp h)
  have restricted : Group K (fun i : ↥A => family i.val) (fun i : ↥A => candidate i.val) J R δ :=
    ⟨fun i => g.valid i.val,fun i => g.support i.val,g.finite,
      fun i j ne => g.delta i.val j.val (fun eq => ne (Subtype.ext eq)),g.count,
      fun i => g.bound i.val,fun i => g.high i.val⟩
  obtain ⟨i,j,ne,T,valid,left,right,hit⟩ :=
    restricted.hit strong small large (fun i => i.property)
  exact nohit i.val j.val (fun eq => ne (Subtype.ext eq)) T valid left right hit

theorem Group.no_root_danger (g : Group K family candidate J R δ)
    (strong : Strong K) (small : ∀ i j, i ≠ j → (K.closure i j).Countable)
    (large : ¬ Countable I) (nohit : NoHit K family candidate)
    (sub : (↑R : Set ι) ⊆ J)
    (homogeneous : ∀ i j, i ≠ j → ∃ f send, Mirror K (family i) (family j) f send ∧
      send (pull Subtype.val (candidate i)) = pull Subtype.val (candidate j))
    (k : I) : ¬ RootDanger K (family k) (candidate k) J R := by
  intro d
  have allDanger : ∀ i, RootDanger K (family i) (candidate i) J R := by
    intro i
    by_cases eq : i = k
    · exact eq.symm ▸ d
    obtain ⟨_,_,m,co⟩ := homogeneous i k eq
    exact d.transfer m (g.valid i) sub (g.delta i k eq) co
  obtain ⟨i,j,ne,T,valid,left,right,hit⟩ := g.hit strong small large allDanger
  exact nohit i j ne T valid left right hit

#print axioms Group.no_root_danger
#print axioms Group.countable_danger
end E949.External
