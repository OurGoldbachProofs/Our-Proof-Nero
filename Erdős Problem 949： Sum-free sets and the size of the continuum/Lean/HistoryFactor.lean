import HistoryExtension

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {X T Y : State α}
    {f : T.data.coord → Y.data.coord}
    {send : (T.data.coord → ℚ) → (Y.data.coord → ℚ)}

theorem Extension.factor (e : Extension T Y f send)
    {l : X.data.coord → Y.data.coord}
    {left : (X.data.coord → ℚ) → (Y.data.coord → ℚ)}
    (full : X.live = Set.univ) (hl : Relabels l left) (sub : l '' X.live ⊆ Y.live) :
    ∃ (a : X.data.coord → T.data.coord)
      (A : (X.data.coord → ℚ) → (T.data.coord → ℚ)),
      l = f ∘ a ∧ left = send ∘ A ∧ Relabels a A := by
  rw [e.range_eq] at sub
  have inside : ∀ i, ∃ j, f j = l i := fun i => sub ⟨i,by rw [full]; exact Set.mem_univ i,rfl⟩
  choose a ha using inside
  refine ⟨a,pull f ∘ left,funext (fun i => (ha i).symm),?_,?_,?_⟩
  · funext x
    apply Eq.symm
    apply e.labels.restore
    intro j hj
    apply hl.2
    rintro ⟨i,rfl⟩
    exact hj ⟨a i,ha i⟩
  · intro x i
    change left x (f (a i)) = x i
    rw [ha, hl.1]
  · intro x j outside
    apply hl.2
    rintro ⟨i,eq⟩
    exact outside ⟨i,e.injective ((ha i).trans eq)⟩

theorem Extension.reflect_branch (e : Extension T Y f send)
    {a : X.data.coord → T.data.coord}
    (inj : Set.InjOn (f ∘ a) X.live) (b : Branch X.data Y.data X.live (f ∘ a)) : Branch X.data T.data X.live a where
  order i hi j hj := (b.order i hi j hj).trans
    (e.branch.order _ (e.every _) _ (e.every _)).symm
  comparison j hj D hD := by
    have rule := e.branch.comparison (a j) (e.every _) (D.image a) (fun k _ => e.every k)
    rw [Finset.image_image] at rule
    exact (b.comparison j hj D hD).trans rule.symm
  closure i hi j hj ne k hk := by
    by_cases eq : a i = a j
    · have inj : a i ≠ a j := by
        intro same
        exact ne (inj hi hj (congrArg f same))
      exact False.elim (inj eq)
    · exact (b.closure i hi j hj ne k hk).trans
        (e.branch.closure _ (e.every _) _ (e.every _) eq _ (e.every _)).symm

theorem Extension.reflect_table (e : Extension T Y f send)
    (he : ∀ i, Y.data.ht (f i) = T.data.ht i)
    (pe : ∀ i j, Y.data.pair (f i) (f j) = T.data.pair i j)
    {a b : X.data.coord → T.data.coord} {strong : Prop} {t t' : α}
    (table : CopyTable X.live (f ∘ a) (f ∘ b)
      Y.data.ht Y.data.pair Y.data.closure strong t)
    (transfer : strong → ∀ i, T.data.ht i ≤ t' → Y.data.ht (f i) ≤ t) :
    CopyTable X.live a b T.data.ht T.data.pair T.data.closure strong t' := by
  have common : root X.live a b ⊆ root X.live (f ∘ a) (f ∘ b) :=
    fun _ h => ⟨h.1,congrArg f h.2⟩
  have priv : petal X.live a b ⊆ petal X.live (f ∘ a) (f ∘ b) :=
    fun _ h => ⟨h.1,fun eq => h.2 (e.injective eq)⟩
  constructor
  · intro i hi j hj eq
    exact table.left hi hj (congrArg f eq)
  · intro i hi j hj eq
    exact table.right hi hj (congrArg f eq)
  · intro i hi j hj eq
    exact table.overlap i hi j hj (congrArg f eq)
  · intro i hi j hj ne k hk
    have bad := table.avoid i (common hi) j (common hj) ne k (priv hk)
    have diff : a i ≠ a j := fun eq => ne (table.left hi.1 hj.1 (congrArg f eq))
    exact ⟨fun h => bad.1 ((e.branch.closure _ (e.every _) _ (e.every _) diff _ (e.every _)).mp h),
      fun h => bad.2 ((e.branch.closure _ (e.every _) _ (e.every _) diff _ (e.every _)).mp h)⟩
  · intro i hi j hj k hk kcase
    have high := table.cross i (priv hi) j (priv hj) k hk
      (kcase.imp_right (fun eq => congrArg f eq))
    simpa only [Function.comp_apply,he,pe] using high
  · intro strong' i hi
    simpa only [Function.comp_apply,he] using table.same strong' i hi
  · intro strong' i hi low
    exact e.injective (table.low strong' i hi (transfer strong' _ low))

#print axioms Extension.factor
#print axioms Extension.reflect_table
end E949.Restriction.Padding

