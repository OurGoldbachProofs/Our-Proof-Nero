import HistoryPadding

namespace E949.Restriction
open scoped Classical
variable {ι κ ν α : Type} [LinearOrder α] {D : Set ι} {E : Set κ}
    {h : ν → α} {rank : ν → ν → α} {F : ν → ν → Set ν}
    {l r : κ → ν} {f : ι → κ} {strong : Prop} {level : α}

theorem CopyTable.precomp (T : CopyTable E l r h rank F strong level)
    (hf : Function.Injective f) (sub : Set.MapsTo f D E) :
    CopyTable D (l ∘ f) (r ∘ f) h rank F strong level := by
  have common : Set.MapsTo f (root D (l ∘ f) (r ∘ f)) (root E l r) :=
    fun _ hi => ⟨sub hi.1,hi.2⟩
  have priv : Set.MapsTo f (petal D (l ∘ f) (r ∘ f)) (petal E l r) :=
    fun _ hi => ⟨sub hi.1,hi.2⟩
  exact {
    left := fun _ hi _ hj e => hf (T.left (sub hi) (sub hj) e)
    right := fun _ hi _ hj e => hf (T.right (sub hi) (sub hj) e)
    overlap := fun i hi j hj e => hf (T.overlap _ (sub hi) _ (sub hj) e)
    avoid := fun i hi j hj ne k hk =>
      T.avoid _ (common hi) _ (common hj) (fun e => ne (hf e)) _ (priv hk)
    cross := fun i hi j hj k hk => T.cross _ (priv hi) _ (priv hj) _ (sub hk)
    same := fun hs i hi => T.same hs _ (sub hi)
    low := fun hs i hi => T.low hs _ (sub hi) }

namespace Padding
variable [OrderBot α] {X Y Z : Frame α} {U : Set X.coord} {V : Set Y.coord}
    {a : X.coord → Y.coord} {b : Y.coord → Z.coord}

theorem Branch.compose (p : Branch X Y U a) (q : Branch Y Z V b)
    (inj : Function.Injective a) (sub : Set.MapsTo a U V) :
    Branch X Z U (b ∘ a) where
  order i hi j hj :=
    (p.order _ hi _ hj).trans (q.order _ (sub hi) _ (sub hj))
  comparison j hj A hA := by
    have inc : ∀ i ∈ A.image a, i ∈ V := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact sub (hA k hk)
    have tr := (p.comparison j hj A hA).trans (q.comparison _ (sub hj) _ inc)
    rw [Finset.image_image] at tr
    exact tr
  closure i hi j hj ne k hk :=
    (p.closure _ hi _ hj ne _ hk).trans
      (q.closure _ (sub hi) _ (sub hj) (fun e => ne (inj e)) _ (sub hk))

#print axioms Branch.compose
#print axioms CopyTable.precomp
end Padding
end E949.Restriction
