import Shuffle

variable {α : Type} [DecidableEq α] [PartialOrder α]

noncomputable def takeLeft {s t : Finset α} (g : LinExt (s∪t)) :
    s ≃ ↥(extSlots g).val :=
  Equiv.ofBijective (fun x => ⟨g.val ⟨x,Finset.mem_union_left _ x.property⟩,
    (extSlots_membership g _).mpr ⟨x,rfl⟩⟩) ⟨by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : ↥(s∪t) => (z : α))
        (g.val.injective (congrArg (fun z : ↥(extSlots g).val => z.val) h)), by
      intro z
      obtain ⟨x,hx⟩ := (extSlots_membership g z.val).mp z.property
      exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def takeRight {s t : Finset α} (h : Disjoint s t) (g : LinExt (s∪t)) :
    t ≃ ↥(extSlots g).valᶜ :=
  Equiv.ofBijective (fun x => ⟨g.val ⟨x,Finset.mem_union_right _ x.property⟩,by
    apply Finset.mem_compl.mpr
    intro hmem
    obtain ⟨a,ha⟩ := (extSlots_membership g _).mp hmem
    have he := congrArg (fun z : ↥(s∪t) => (z : α)) (g.val.injective ha)
    exact Finset.disjoint_left.mp h a.property (he.symm ▸ x.property)⟩) ⟨by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : ↥(s∪t) => (z : α))
        (g.val.injective (congrArg (fun z : ↥(extSlots g).valᶜ => z.val) h)), by
      intro z
      let x := g.val.symm z.val
      have hx : g.val x = z.val := g.val.apply_symm_apply z.val
      rcases Finset.mem_union.mp x.property with hs|ht
      · exact False.elim ((Finset.mem_compl.mp z.property)
          ((extSlots_membership g z.val).mpr ⟨⟨x,hs⟩,hx⟩))
      · exact ⟨⟨x,ht⟩,Subtype.ext hx⟩⟩

theorem extSlots_left_card {s t : Finset α} (g : LinExt (s∪t)) :
    (extSlots g).val.card = s.card := (Finset.mem_powersetCard.mp (extSlots g).property).2

theorem extSlots_right_card {s t : Finset α} (h : Disjoint s t) (g : LinExt (s∪t)) :
    (extSlots g).valᶜ.card=t.card := by
  rw [Finset.card_compl,Fintype.card_fin,extSlots_left_card,Finset.card_union_of_disjoint h,
    Nat.add_sub_cancel_left]

noncomputable def leftLinExt {s t : Finset α} (g : LinExt (s∪t)) : LinExt s := by
  let e := (extSlots g).val.orderIsoOfFin (extSlots_left_card g)
  refine ⟨(takeLeft g).trans e.symm.toEquiv,?_⟩
  intro a b h
  exact e.symm.strictMono (g.property ⟨a,Finset.mem_union_left _ a.property⟩
    ⟨b,Finset.mem_union_left _ b.property⟩ h)

noncomputable def rightLinExt {s t : Finset α} (h : Disjoint s t)
    (g : LinExt (s∪t)) : LinExt t := by
  let e := (extSlots g).valᶜ.orderIsoOfFin (extSlots_right_card h g)
  refine ⟨(takeRight h g).trans e.symm.toEquiv,?_⟩
  intro a b hlt
  exact e.symm.strictMono (g.property ⟨a,Finset.mem_union_right _ a.property⟩
    ⟨b,Finset.mem_union_right _ b.property⟩ hlt)

theorem splitMerge {s t : Finset α} (h : Separate s t) (g : LinExt (s∪t)) :
    mergeLinExt h (extSlots g) (leftLinExt g) (rightLinExt h.1 g) = g := by
  classical
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases Finset.mem_union.mp x.property with hs|ht
  · let a : s := ⟨x,hs⟩
    change (mergeLinExt h (extSlots g) (leftLinExt g) (rightLinExt h.1 g)).val
      ⟨a,Finset.mem_union_left _ a.property⟩ = _
    rw [mergeLinExt_left]
    let e := (extSlots g).val.orderIsoOfFin (extSlots_left_card g)
    change (e (e.symm (takeLeft g a))).val = _
    rw [e.apply_symm_apply]
    rfl
  · let a : t := ⟨x,ht⟩
    change (mergeLinExt h (extSlots g) (leftLinExt g) (rightLinExt h.1 g)).val
      ⟨a,Finset.mem_union_right _ a.property⟩ = _
    rw [mergeLinExt_right]
    let e := (extSlots g).valᶜ.orderIsoOfFin (extSlots_right_card h.1 g)
    change (e (e.symm (takeRight h.1 g a))).val = _
    rw [e.apply_symm_apply]
    rfl

theorem mergeInjective {s t : Finset α} (h : Separate s t) :
    Function.Injective (fun z : chosenSlots (s∪t).card s.card × LinExt s × LinExt t =>
      mergeLinExt h z.1 z.2.1 z.2.2) := by
  rintro ⟨u,a,b⟩ ⟨v,c,d⟩ he
  change mergeLinExt h u a b = mergeLinExt h v c d at he
  have huv := congrArg extSlots he
  rw [extSlots_merge h,extSlots_merge h] at huv
  subst v
  have ha : a=c := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx := congrArg (fun g : LinExt (s∪t) => g.val ⟨x,Finset.mem_union_left _ x.property⟩) he
    rw [mergeLinExt_left,mergeLinExt_left] at hx
    exact Sum.inl.inj ((shuffleEquiv (Finset.card_union_of_disjoint h.1) u).injective hx)
  have hb : b=d := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx := congrArg (fun g : LinExt (s∪t) => g.val ⟨x,Finset.mem_union_right _ x.property⟩) he
    rw [mergeLinExt_right,mergeLinExt_right] at hx
    exact Sum.inr.inj ((shuffleEquiv (Finset.card_union_of_disjoint h.1) u).injective hx)
  subst c
  subst d
  rfl

theorem numLE_union {s t : Finset α} (h : Separate s t) :
    numLE (s∪t) = ((s∪t).card.choose s.card)*numLE s*numLE t := by
  let f := fun z : chosenSlots (s∪t).card s.card × LinExt s × LinExt t =>
    mergeLinExt h z.1 z.2.1 z.2.2
  have hf : Function.Surjective f := fun g =>
    ⟨(extSlots g,leftLinExt g,rightLinExt h.1 g),splitMerge h g⟩
  let e := Equiv.ofBijective f ⟨mergeInjective h,hf⟩
  have he := Nat.card_congr e.symm
  simpa [numLE,Nat.card_prod,chosenSlots_card,mul_assoc] using he
