import ShuffleCount
import Witness

variable {α : Type} [PartialOrder α]

def ExtPattern (n : ℕ) (rel : Fin n → Fin n → Bool) : Type :=
  {g : Equiv.Perm (Fin n) // ∀ i j : Fin n, rel i j = true → g i < g j}

instance (n : ℕ) (rel : Fin n → Fin n → Bool) : Fintype (ExtPattern n rel) :=
  inferInstanceAs (Fintype {g : Equiv.Perm (Fin n) // ∀ i j : Fin n, rel i j = true → g i < g j})

theorem count_pattern {s : Finset α} {n : ℕ} (e : Fin n ≃ s)
    (rel : Fin n → Fin n → Bool)
    (h : ∀ i j, (e i : α) < e j ↔ rel i j = true) :
    numLE s = Nat.card (ExtPattern n rel) := by
  have hc : s.card=n := by
    simpa using (Fintype.card_congr e.symm)
  let f := finCongr hc
  let E : (s ≃ Fin s.card) ≃ Equiv.Perm (Fin n) :=
    ⟨fun g => e.trans (g.trans f),fun g => e.symm.trans (g.trans f.symm),by
      intro g
      ext x
      simp,by
      intro g
      ext x
      simp⟩
  unfold numLE
  apply Nat.card_congr
  apply Equiv.subtypeEquiv E
  intro g
  change (∀ i j : s, (i : α) < j → g i < g j) ↔
    (∀ i j : Fin n, rel i j = true → f (g (e i)) < f (g (e j)))
  have hf (a b : Fin s.card) : f a < f b ↔ a < b := by
    subst n
    rfl
  simp only [hf]
  constructor
  · intro hg i j hij
    exact hg (e i) (e j) ((h i j).mpr hij)
  · intro hg i j hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hg i j ((h i j).mp hij)

def corrFourRel (i j : Fin 4) : Bool :=
  decide ((i=0 ∧ j=3) ∨ (i=2 ∧ j=1) ∨ (i=2 ∧ j=3))

def corrNoXRel (i j : Fin 3) : Bool := decide (i=1 ∧ (j=0 ∨ j=2))
def corrNoYRel (i j : Fin 3) : Bool := decide ((i=0 ∨ i=1) ∧ j=2)
def corrBothRel (i j : Fin 2) : Bool := decide (i=0 ∧ j=1)

theorem corrFour_count : Nat.card (ExtPattern 4 corrFourRel) = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem corrNoX_count : Nat.card (ExtPattern 3 corrNoXRel) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem corrNoY_count : Nat.card (ExtPattern 3 corrNoYRel) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem corrBoth_count : Nat.card (ExtPattern 2 corrBothRel) = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel
