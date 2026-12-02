"""Check for issues with the data."""

import yaml
from typing import Any
from yaml.nodes import Node

# Create custom loader to check for duplicates
class DuplicateKeyCheckLoader(yaml.SafeLoader):
    """YAML loader that raises on duplicate keys."""

    def construct_mapping(self, node: Node, deep: bool = False) -> dict[Any, Any]:
        """Construct a mapping while rejecting duplicate keys."""
        mapping = {}
        for key_node, value_node in node.value:
            key = self.construct_object(key_node)
            if key in mapping:
                raise ValueError(f"Duplicate key found in YAML: {key}")
            mapping[key] = self.construct_object(value_node)
        return mapping

with open('_data/sources.yml') as f:
    sources = yaml.load(f, Loader=DuplicateKeyCheckLoader)

# Check for missing dates and strings. Trivial bounds have no date by design.
UNDATED_SOURCES = {'trivial'}
missing_dates = [id for id, source in sources.items() if 'date' not in source and id not in UNDATED_SOURCES]
missing_strings = [id for id, source in sources.items() if 'string' not in source]

if missing_dates:
    print(f"Warning: {len(missing_dates)} sources are missing dates: {', '.join(missing_dates)}")
if missing_strings:
    print(f"Warning: {len(missing_strings)} sources are missing string representations: {', '.join(missing_strings)}")

# A "|" in a description is read as a Markdown table cell and breaks the page,
# even inside math, so absolute values need \lvert and \rvert instead.
with open('constants/families.yml') as f:
    families = yaml.load(f, Loader=yaml.CSafeLoader)
for id, family in families.items():
    for field in ('description', 'description_template'):
        if '|' in family.get(field, ''):
            raise ValueError(f"Family {id} has '|' in its {field}; use \\lvert and \\rvert instead")
