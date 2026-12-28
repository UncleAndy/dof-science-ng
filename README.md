# DOF-SCIENCE-NG

Исследования математического ядра [DOF-CORE-NG](https://github.com/UncleAndy/dof-core-ng). Какие возможности отдельных участников совместимы? Когда сохранение элемента даёт больше совместных продолжений? Что остаётся доступным другим после исчезновения автора открытия?

[Все исследования по порядку и их зависимости](PLAN.ru.md) · [Обзор H16–H24](REVIEW-H16-H24.ru.md) · [Протокол повторной проверки](PROTOCOL-H16-H24.ru.md)

В каждом каталоге `README.ru.md` содержит постановку и статус, `protocol.ru.md` фиксирует условия проверки, `research.ru.md` приводит доказательства, контрпримеры и границы вывода. Числа относятся к указанным моделям. Короткие идентификаторы ранних редакций исследований относятся к истории до выделения этой серии в отдельный репозиторий.

## С чего начать

- [H1. Совместное пространство возможностей](H1-joint-space/research.ru.md) и [H8. Сохранение полного состава](H8-system-integrity/research.ru.md).
- [H15. Связь численных профилей с деревьями](H15-constructive-closure/research.ru.md) и [H21. Допустимость коллапса](H21-collapse-admissibility/research.ru.md).
- [H22. Кластерный расчёт](H22-cluster-refinement/research.ru.md) и [H23. Несовместимые сочетания](H23-incompatibility-sources/research.ru.md).
- [H24. Наследие выбора](H24-post-collapse-legacy/research.ru.md) и [H25. Порождение и передача возможностей](H25-generation-and-inheritance/research.ru.md).
- [H26. Оракул](H26-oracle/research.ru.md), [H27. Время на прогноз](H27-time-cost/research.ru.md) и [H28. Практический предел допустимости коллапса](H28-collapse-under-uncertainty/research.ru.md).
- [H29. Способы реализации](H29-variants-and-realizations/research.ru.md), [H30. Горизонт различимости](H30-horizon-refinement/research.ru.md), [H31. Разрешение прогноза](H31-oracle-resolution/research.ru.md) и [H32. Инвариантность представления](H32-representation-invariance/research.ru.md).
- [H33. Угасание последствий](H33-fading-effects/research.ru.md), [H34. Слияние продолжений](H34-continuation-equivalence/research.ru.md), [H35. Пути и надёжность](H35-routes-and-reliability/research.ru.md) и [H36. Сравнение ветвей](H36-matched-comparisons/research.ru.md).
- [H37. Профили отказов и гарантия до получения сведений](H37-failure-profiles/research.ru.md). Проверка: `python3 -B H37-failure-profiles/verify.py`.
- [H38. Любая выделяемая подсистема: изменение целевого принципа](H38-any-subsystem/research.ru.md). [Проверка](H38-any-subsystem/README.ru.md): `python3 -B H38-any-subsystem/verify.py`.

## Воспроизведение

Для расчётов нужен Python 3 без `-O`. Пример из корня репозитория:

```sh
(cd H1-joint-space && python3 -B check.py | diff -u results.json -)
```

Для проверки доказательств H15, H16, H19 и H25 нужны Lean 4.29.1 и Git. Поместите репозиторий ядра рядом с `DOF-SCIENCE-NG` под именем `DOF-CORE-NG`. Проверяющие программы читают `lean/DOF.lean` из коммита `b12cf6cd69255cd450798dc9d1a11b8c08f1afe9` и сверяют контрольную сумму. Если соседнего репозитория нет, можно положить точную копию этого файла под именем `DOF.lean` в каждый из четырёх каталогов.

```sh
python3 -B H15-constructive-closure/verify.py
python3 -B verify_h16_h24.py
python3 -B H25-generation-and-inheritance/verify.py
```

Для [сквозной проверки H26–H28](verify_h26_h28.py) нужны Python 3.10 или новее и Lean 4.29.1. Эти исследования не требуют соседнего репозитория. Проверка повторяет расчёты, сверяет примеры с таблицами и проверяет пять утверждений H28 в Lean.

```sh
python3 -B verify_h26_h28.py
```

[Сквозная проверка H29–H32](verify_h29_h32.py) использует Python 3.10+ и Lean 4.29.1 (Std). Она сверяет связи плана, контрольные примеры и независимые счётчики, повторяет четыре расчёта и проверяет зависимости 13 утверждений Lean. Соседний репозиторий не нужен.

```sh
python3 -B verify_h29_h32.py
```

[Проверка H33–H36](verify_h33_h36.py): Python 3.10+ и Lean 4.29.1 (Std). Сверяет протоколы и ссылки, независимые подсчёты и контрольные примеры, воспроизводит четыре расчёта и проверяет зависимости 11 утверждений Lean.

```sh
python3 -B verify_h33_h36.py
```
