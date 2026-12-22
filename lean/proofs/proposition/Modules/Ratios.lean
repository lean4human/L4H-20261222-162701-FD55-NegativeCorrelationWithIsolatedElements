import CountValues

variable {α : Type} [DecidableEq α] [PartialOrder α]

omit [DecidableEq α] in
theorem separate_subset {s B t : Finset α} (h : Separate s B) (ht : t ⊆ s) :
    Separate t B := by
  exact ⟨Finset.disjoint_of_subset_left ht h.1,fun a ha b hb => h.2 a (ht ha) b hb⟩

theorem fourEndpoints {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    Endpoints (s∪B) x y ∧ Incomp x y := by
  rcases h with ⟨hs,hc,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hc
  have hx : x∈s := by simp [hs]
  have hy : y∈s := by simp [hs]
  have hzx (a : α) (ha : a∈s) : ¬ a < x := by
    rw [hr a ha x hx]
    simp [hxy,hxw]
  have hyz' (a : α) (ha : a∈s) : ¬ y < a := by
    rw [hr y hy a ha]
    simp [hxy.symm,hyz]
  refine ⟨⟨Finset.mem_union_left _ hx,Finset.mem_union_left _ hy,hxy,?_,?_⟩,?_⟩
  · intro a ha ht
    rcases Finset.mem_union.mp ha with ha|ha
    · exact hzx a ha ht
    · exact (hsep.2 x hx a ha).2 (le_of_lt ht)
  · intro a ha ht
    rcases Finset.mem_union.mp ha with ha|ha
    · exact hyz' a ha ht
    · exact (hsep.2 y hy a ha).1 (le_of_lt ht)
  · constructor
    · intro he
      have hlt : x < y := lt_of_le_of_ne he hxy
      rw [hr x hx y hy] at hlt
      simp [hyw,hxz] at hlt
    · intro he
      have hlt : y < x := lt_of_le_of_ne he hxy.symm
      exact hyz' x hx hlt

omit [DecidableEq α] in
theorem antichainCount {B : Finset α} (h : ∀ a ∈ B, ∀ b ∈ B, ¬ a < b) :
    numLE B = (B.card).factorial := by
  let e := B.equivFin
  have he : numLE B = Nat.card (ExtPattern B.card (fun _ _ => false)) :=
    count_pattern e.symm _ (by
      intro i j
      simp only [Bool.false_eq_true,iff_false]
      exact h _ (e.symm i).property _ (e.symm j).property)
  rw [he]
  let f : ExtPattern B.card (fun _ _ => false) ≃ Equiv.Perm (Fin B.card) :=
    ⟨Subtype.val,fun a => ⟨a,by simp⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

theorem fourWithIsolatesRatios {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    R s x y = 5/4 ∧ R (s∪B) x y = 255/256 ∧ R (s∪B) x y < 1 := by
  obtain ⟨hc,hcx,hcy,hcxy⟩ := coreCounts h
  rcases h with ⟨hs,hcard,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hcard
  have hx : x∈s := by simp [hs]
  have hy : y∈s := by simp [hs]
  have hnX : x ∉ B := fun h => Finset.disjoint_left.mp hsep.1 hx h
  have hnY : y ∉ B := fun h => Finset.disjoint_left.mp hsep.1 hy h
  have hEX : (s∪B).erase x = s.erase x ∪ B := by rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hnX]
  have hEY : (s∪B).erase y = s.erase y ∪ B := by rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hnY]
  have hEXY : sQ (s∪B) x y = sQ s x y ∪ B := by
    unfold sQ
    rw [hEX,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hnY]
  have hu := numLE_union hsep
  have hux := numLE_union (separate_subset hsep (Finset.erase_subset x s))
  have huy := numLE_union (separate_subset hsep (Finset.erase_subset y s))
  have hsQsub : sQ s x y ⊆ s := by
    unfold sQ
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have huxy := numLE_union (separate_subset hsep hsQsub)
  have hBin := antichainCount hanti
  rw [hB] at hBin
  have hcxsize : (s.erase x).card=3 := by rw [Finset.card_erase_of_mem hx,hcard]
  have hcysize : (s.erase y).card=3 := by rw [Finset.card_erase_of_mem hy,hcard]
  have hcqsize : (sQ s x y).card=2 := by
    unfold sQ
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩),hcxsize]
  rw [Finset.card_union_of_disjoint hsep.1,hcard,hB,hc,hBin] at hu
  rw [Finset.card_union_of_disjoint (separate_subset hsep (Finset.erase_subset x s)).1,hcxsize,hB,hcx,hBin] at hux
  rw [Finset.card_union_of_disjoint (separate_subset hsep (Finset.erase_subset y s)).1,hcysize,hB,hcy,hBin] at huy
  rw [Finset.card_union_of_disjoint (separate_subset hsep hsQsub).1,hcqsize,hB,hcxy,hBin] at huxy
  have heR : R s x y = 5/4 := by
    unfold R
    rw [hc,hcx,hcy,hcxy]
    norm_num
  refine ⟨heR,?_,?_⟩
  · unfold R
    rw [hEX,hEY,hEXY,hu,hux,huy,huxy]
    norm_num [Nat.choose,Nat.factorial]
  · unfold R
    rw [hEX,hEY,hEXY,hu,hux,huy,huxy]
    norm_num [Nat.choose,Nat.factorial]
