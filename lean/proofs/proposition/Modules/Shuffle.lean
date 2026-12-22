import Target
import Mathlib

variable {α : Type} [DecidableEq α]

noncomputable def unionEquiv (s t : Finset α) (h : Disjoint s t) :
    s ⊕ t ≃ ↥(s ∪ t) := by
  let a : s → ↥(s ∪ t) := fun x => ⟨x,Finset.mem_union_left _ x.property⟩
  let b : t → ↥(s ∪ t) := fun x => ⟨x,Finset.mem_union_right _ x.property⟩
  refine Equiv.ofBijective (Sum.elim a b) ⟨?_,?_⟩
  · intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : ↥(s ∪ t) => (z : α)) he))
      | inr y =>
        have hv : (x : α) = y := congrArg (fun z : ↥(s ∪ t) => (z : α)) he
        exact False.elim (Finset.disjoint_left.mp h x.property (hv.symm ▸ y.property))
    | inr x =>
      cases y with
      | inl y =>
        have hv : (x : α) = y := congrArg (fun z : ↥(s ∪ t) => (z : α)) he
        exact False.elim (Finset.disjoint_left.mp h y.property (hv ▸ x.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : ↥(s ∪ t) => (z : α)) he))
  · intro v
    rcases Finset.mem_union.mp v.property with hv|hv
    · exact ⟨Sum.inl ⟨v,hv⟩,rfl⟩
    · exact ⟨Sum.inr ⟨v,hv⟩,rfl⟩

theorem unionEquiv_left {s t : Finset α} (h : Disjoint s t) (x : s) :
    ((unionEquiv s t h (Sum.inl x) : ↥(s∪t)) : α) = x := rfl

theorem unionEquiv_right {s t : Finset α} (h : Disjoint s t) (x : t) :
    ((unionEquiv s t h (Sum.inr x) : ↥(s∪t)) : α) = x := rfl

abbrev chosenSlots (m k : ℕ) := ↥((Finset.univ : Finset (Fin m)).powersetCard k)

theorem chosenSlots_card (m k : ℕ) : Nat.card (chosenSlots m k) = Nat.choose m k := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
  simp

noncomputable def shuffleEquiv {m k l : ℕ} (hk : m = k+l) (u : chosenSlots m k) :
    Fin k ⊕ Fin l ≃ Fin m := by
  classical
  have hU : u.val.card = k := (Finset.mem_powersetCard.mp u.property).2
  have hV : u.valᶜ.card = l := by
    rw [Finset.card_compl,hU,Fintype.card_fin,hk,Nat.add_sub_cancel_left]
  exact (Equiv.sumCongr (u.val.orderIsoOfFin hU).toEquiv
    ((u.valᶜ.orderIsoOfFin hV).toEquiv.trans (Equiv.subtypeEquivRight
      (fun _ => Finset.mem_compl)))).trans (Equiv.sumCompl (fun x => x ∈ u.val))

theorem shuffleEquiv_left_mono {m k l : ℕ} (hk : m=k+l) (u : chosenSlots m k) :
    StrictMono (fun i => shuffleEquiv hk u (Sum.inl i)) := by
  intro a b h
  exact (Finset.orderIsoOfFin u.val (Finset.mem_powersetCard.mp u.property).2).strictMono h

theorem shuffleEquiv_right_mono {m k l : ℕ} (hk : m=k+l) (u : chosenSlots m k) :
    StrictMono (fun i => shuffleEquiv hk u (Sum.inr i)) := by
  intro a b h
  classical
  have hc : u.valᶜ.card=l := by
    rw [Finset.card_compl,(Finset.mem_powersetCard.mp u.property).2,Fintype.card_fin,hk,Nat.add_sub_cancel_left]
  exact (Finset.orderIsoOfFin u.valᶜ hc).strictMono h

theorem shuffleEquiv_left_mem {m k l : ℕ} (hk : m=k+l) (u : chosenSlots m k) (i : Fin k) :
    shuffleEquiv hk u (Sum.inl i) ∈ u.val := by
  exact ((Finset.orderIsoOfFin u.val (Finset.mem_powersetCard.mp u.property).2) i).property

theorem shuffleEquiv_right_not_mem {m k l : ℕ} (hk : m=k+l) (u : chosenSlots m k) (i : Fin l) :
    shuffleEquiv hk u (Sum.inr i) ∉ u.val := by
  classical
  have hc : u.valᶜ.card=l := by
    rw [Finset.card_compl,(Finset.mem_powersetCard.mp u.property).2,Fintype.card_fin,hk,Nat.add_sub_cancel_left]
  exact Finset.mem_compl.mp ((Finset.orderIsoOfFin u.valᶜ hc) i).property

variable [PartialOrder α]

noncomputable def mergeLinExt {s t : Finset α} (h : Separate s t)
    (u : chosenSlots (s∪t).card s.card) (as : LinExt s) (at' : LinExt t) :
    LinExt (s∪t) := by
  classical
  let e := unionEquiv s t h.1
  let i := shuffleEquiv (Finset.card_union_of_disjoint h.1) u
  refine ⟨e.symm.trans ((Equiv.sumCongr as.val at'.val).trans i),?_⟩
  intro x y hxy
  have hx := e.apply_symm_apply x
  have hy := e.apply_symm_apply y
  rcases he : e.symm x with a|a <;> rcases hf : e.symm y with b|b
  · change i ((Equiv.sumCongr as.val at'.val) (e.symm x)) <
      i ((Equiv.sumCongr as.val at'.val) (e.symm y))
    rw [he,hf]
    exact shuffleEquiv_left_mono _ u (as.property a b (by
      rw [he] at hx
      rw [hf] at hy
      have hxa : (x : α) = a := congrArg (fun z : ↥(s∪t) => (z : α)) hx.symm
      have hyb : (y : α) = b := congrArg (fun z : ↥(s∪t) => (z : α)) hy.symm
      rwa [← hxa,← hyb]))
  · rw [he] at hx
    rw [hf] at hy
    apply False.elim
    apply (h.2 a.val a.property b.val b.property).1
    rw [← hx,← hy] at hxy
    exact le_of_lt hxy
  · rw [he] at hx
    rw [hf] at hy
    apply False.elim
    apply (h.2 b.val b.property a.val a.property).2
    rw [← hx,← hy] at hxy
    exact le_of_lt hxy
  · change i ((Equiv.sumCongr as.val at'.val) (e.symm x)) <
      i ((Equiv.sumCongr as.val at'.val) (e.symm y))
    rw [he,hf]
    exact shuffleEquiv_right_mono _ u (at'.property a b (by
      rw [he] at hx
      rw [hf] at hy
      have hxa : (x : α) = a := congrArg (fun z : ↥(s∪t) => (z : α)) hx.symm
      have hyb : (y : α) = b := congrArg (fun z : ↥(s∪t) => (z : α)) hy.symm
      rwa [← hxa,← hyb]))

noncomputable def extSlots {s t : Finset α} (g : LinExt (s∪t)) :
    chosenSlots (s∪t).card s.card := by
  let e : s ↪ ↥(s∪t) := ⟨fun x => ⟨x,Finset.mem_union_left _ x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥(s∪t) => (z : α)) h)⟩
  let q := Finset.univ.map (e.trans g.val.toEmbedding)
  exact ⟨q,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [q]⟩⟩

theorem extSlots_membership {s t : Finset α} (g : LinExt (s∪t)) (z : Fin (s∪t).card) :
    z ∈ (extSlots g).val ↔ ∃ a : s, g.val ⟨a,Finset.mem_union_left _ a.property⟩ = z := by
  unfold extSlots
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  rfl

theorem mergeLinExt_left {s t : Finset α} (h : Separate s t)
    (u : chosenSlots (s∪t).card s.card) (a : LinExt s) (b : LinExt t) (x : s) :
    (mergeLinExt h u a b).val ⟨x,Finset.mem_union_left _ x.property⟩ =
      shuffleEquiv (Finset.card_union_of_disjoint h.1) u (Sum.inl (a.val x)) := by
  unfold mergeLinExt
  change shuffleEquiv (Finset.card_union_of_disjoint h.1) u
    ((Equiv.sumCongr a.val b.val) ((unionEquiv s t h.1).symm (unionEquiv s t h.1 (Sum.inl x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem mergeLinExt_right {s t : Finset α} (h : Separate s t)
    (u : chosenSlots (s∪t).card s.card) (a : LinExt s) (b : LinExt t) (x : t) :
    (mergeLinExt h u a b).val ⟨x,Finset.mem_union_right _ x.property⟩ =
      shuffleEquiv (Finset.card_union_of_disjoint h.1) u (Sum.inr (b.val x)) := by
  unfold mergeLinExt
  change shuffleEquiv (Finset.card_union_of_disjoint h.1) u
    ((Equiv.sumCongr a.val b.val) ((unionEquiv s t h.1).symm (unionEquiv s t h.1 (Sum.inr x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem extSlots_merge {s t : Finset α} (h : Separate s t)
    (u : chosenSlots (s∪t).card s.card) (a : LinExt s) (b : LinExt t) :
    extSlots (mergeLinExt h u a b) = u := by
  apply Subtype.ext
  ext z
  rw [extSlots_membership]
  constructor
  · rintro ⟨x,rfl⟩
    rw [mergeLinExt_left]
    exact shuffleEquiv_left_mem _ _ _
  · intro hz
    let e := shuffleEquiv (Finset.card_union_of_disjoint h.1) u
    obtain ⟨i,hi⟩ := e.surjective z
    cases i with
    | inl i =>
      obtain ⟨x,hx⟩ := a.val.surjective i
      refine ⟨x,?_⟩
      rw [mergeLinExt_left,hx]
      exact hi
    | inr i =>
      have hn : e (Sum.inr i) ∉ u.val := shuffleEquiv_right_not_mem _ _ _
      exact False.elim (hn (hi.symm ▸ hz))
